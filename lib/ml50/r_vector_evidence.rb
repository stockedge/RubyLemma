# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module RVectorEvidence
    module_function

    LIMIT = 2**31 - 1
    SOURCE = "test/fixtures/ml50/r118/aggregate.R"
    CHANGES = [
      ["x + y", "x - y"], ["x + y", "x + rev(y)"], ["na.rm = TRUE", "na.rm = FALSE"],
      ["sum(is.na(v))", "sum(!is.na(v))"], ["v[k]", "v[k+1L]"],
      ["is.na(z)", "is.nan(z)"], ["is.nan(z)", "is.na(z)"], ["sum(v,", "sum(abs(v),"]
    ].map(&:freeze).freeze

    def aggregate(row, edit = nil)
      x, y, index, z = row
      y = y.reverse if edit == "x + rev(y)"
      short, long = [x.length, y.length].minmax
      fractional = short.positive? && long % short != 0
      overflow = false
      values = Array.new(short.zero? ? 0 : long) do |i|
        a, b = x[i % x.length], y[i % y.length]
        next if a.nil? || b.nil?

        value = edit == "x - y" ? a - b : a + b
        next value if value.abs <= LIMIT

        # INT_MIN is reserved for NA_integer_.
        overflow = true
        nil
      end
      valid = values.compact
      missing = values.size - valid.size
      total = edit == "sum(abs(v)," ? valid.sum(&:abs) : valid.sum
      total = "_" if edit == "na.rm = FALSE" && missing.positive?
      index += 1 if edit == "v[k+1L]"
      overflow ||= index > LIMIT
      nan = z.count("NaN")
      absent = nan + z.count(nil)
      [total, edit == "sum(!is.na(v))" ? valid.size : missing, values[index - 1] || "_",
       edit == "is.nan(z)" ? nan : absent, edit == "is.na(z)" ? absent : nan,
       fractional ? 1 : 0, overflow ? 1 : 0].join(" ")
    end

    def check_run!(entry, mode, path, values = nil)
      argv = entry.fetch("argv")
      suffix = %w[--vanilla --slave -f tools/ml50_r.R --args] + [mode, path]
      prefix = %w[env LC_ALL=C R_DEFAULT_PACKAGES=NULL]
      if argv.first(2) == %w[wsl.exe -e]
        root = argv[5].to_s[/\AR_HOME=(.+)\/usr\/lib\/R\z/, 1]
        raise "missing R runtime root" unless root

        prefix = %w[wsl.exe -e] + prefix + [
          "R_HOME=#{root}/usr/lib/R", "R_SHARE_DIR=#{root}/usr/share/R/share",
          "LD_LIBRARY_PATH=#{root}/usr/lib/R/lib:#{root}/usr/lib/x86_64-linux-gnu/blas",
          "#{root}/usr/lib/R/bin/exec/R"
        ]
      else
        prefix << "R"
      end
      raise "wrong R invocation" unless argv == prefix + suffix
      return unless values

      raise "wrong R output for #{path}" unless entry["stdout"] == Digest::SHA256.hexdigest(values.join("\n") + "\n")
    end

    def validate!(report)
      inputs = report.fetch("inputs")
      digest = ->(v) { RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => v }) }
      unless report["seed"] == 118 && digest.call(inputs) == "c4deed8ce60a8ec768ba24f1808b6e4e50f57bcc4a84617d7cbb0f9c0c775677" &&
             digest.call(report["ir"]) == "0a6ca96986d1f264ec69d1663181789c0750ecbe778a20c72e298feecc10a791" &&
             report["generated_sha256"] == "cb1e4eb093273c93012206cbfd0437e85e8af813f999502bd9c9639244a4630e" &&
             report["reverse_sha256"] == "8f8eaeb86d097076e4bc346a212a39081343c7c197d50030b1d58414fa7e4dbb" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "changed R corpus, lowering or generated output"
      end
      expected = inputs.map { |row| aggregate(row) }
      raise "incorrect R oracle" unless report["expected"] == expected

      log = report.fetch("log")
      check_run!(log[0], "lower", SOURCE)
      check_run!(log[2], "run", SOURCE, expected)
      check_run!(log[3], "run", "{tmp}/reverse.R", expected)
      check_run!(log[4], "guards", "{tmp}/reverse.R", report.fetch("invalid"))
      witnesses = report.fetch("mutants")
      raise "wrong R mutation campaign" unless witnesses.map { |m| m["change"] } == CHANGES

      witnesses.each_with_index do |m, j|
        values = inputs.map { |row| aggregate(row, m["change"].last) }
        i = inputs.each_index.find { |k| values[k] != expected[k] }
        unless i && m["input"] == inputs[i] && m["expected"] == expected[i] && m["actual"] == values[i]
          raise "wrong R witness"
        end
        path = "{tmp}/mutant#{j}.R"
        base = 5 + 3 * j
        raise "missing R frontend rejection" unless log[base]["diagnostic"] == "unsupported AST"

        check_run!(log[base], "lower", path)
        check_run!(log[base + 1], "run", path, values)
        check_run!(log[base + 2], "run", path, [values[i]])
      end
    end
  end
end
