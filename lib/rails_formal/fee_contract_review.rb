# frozen_string_literal: true

require_relative "quote_reference"

module RailsFormal
  # Offline comparison of unsigned records. No binary is loaded here.
  module FeeContractReview
    module_function

    def summarize(rows, expected, contract, width)
      return { contract: contract, status: "not_recorded" } if rows.nil?
      raise ArgumentError, "incomplete #{contract} domain" unless rows.is_a?(Array) && rows.size == expected.size

      boundary = []
      differences = []
      rows.each_with_index do |row, i|
        reference = expected.fetch(i)
        unless row.is_a?(Array) && row.size == reference.size && row.take(width).eql?(reference.take(width))
          raise ArgumentError, "invalid or reordered #{contract} input at #{i}"
        end
        boundary << row if row[width - 1] == 751
        differences << { expected: reference, observed: row } unless row.eql?(reference)
      end
      { contract: contract, status: "observed", count: rows.size, at_751: boundary, differences: differences }
    end

    def run(report, lean: false)
      domain = (0..3).to_a.product((0..751).to_a)
      policy = domain.map { |input| input + QuoteReference.decision(*input) }
      abi = policy.first(751).map { |row| [row[1], 0, row[4]] }
      abi.concat([[751, 1, 0xA5A5A5A5], [0xFFFFFFFF, 1, 0xA5A5A5A5], [nil, 2, nil]])
      rails_abi = domain.map { |role, amount| [role, *abi.fetch(amount)] }
      backends = %w[c rust].to_h do |name|
        data = report.fetch(name)
        digest = data.fetch("library_sha256")
        unless digest.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/)
          raise ArgumentError, "invalid #{name} library digest"
        end
        { "python" => data.dig("python", "library_sha256"), "rails" => data.dig("rails", "native", "library_sha256"),
          "kotlin" => data["kotlin_library_sha256"] }.each do |caller, observed|
          next if caller == "kotlin" && observed.nil?
          raise ArgumentError, "#{name} #{caller} library mismatch" unless observed == digest
        end
        calls = {
          ruby: summarize(data["ruby"], abi, "#191 W191.1", 1),
          python: summarize(data.dig("python", "calls"), abi, "#191 W191.1", 1),
          kotlin_jvm: summarize(data["kotlin"], abi, "#191 W191.1", 1),
          rails: summarize(data.dig("rails", "native", "calls"), rails_abi, "#191 W191.1", 2)
        }
        decisions = {
          ruby: summarize(data["ruby_policy"], policy, "#95 W95.7", 2),
          python: summarize(data["oracle"], policy, "#95 W95.7", 2),
          rails: summarize(data.dig("rails", "decisions"), policy, "#95 W95.7", 2)
        }
        [name, { library_sha256: digest, kotlin_library_sha256: data["kotlin_library_sha256"],
                 abi: calls, policy: decisions }]
      end
      if backends["c"][:library_sha256] == backends["rust"][:library_sha256]
        raise ArgumentError, "C and Rust require distinct binaries"
      end
      model = { status: "not_run" }
      if lean
        require_relative "fee_model_replay"
        model = FeeModelReplay.run(policy, abi)
        # Transitive comparison is valid only after both model enumerations
        # agree exactly with the very same reference rows used above.
        backends.each_value do |backend|
          %i[policy abi].each do |kind|
            backend.fetch(kind).each_value do |stream|
              stream[:lean_comparison] = if model[:status] != "model_agrees" || stream[:status] != "observed"
                                           "unavailable"
                                         elsif stream[:differences].empty?
                                           "same_rows"
                                         else
                                           "different_rows"
                                         end
            end
          end
        end
      end
      { lean: model, kind: "fee_contract_review", status: "needs_review", normative_approved: false,
        common_amounts: [0, 750], incompatible_amount: 751, backends: backends,
        limitations: %w[unsigned no_provider_attestation no_native_refinement_proof] }
    end
  end
end
