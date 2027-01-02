# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "openssl"
require "rbconfig"
require "time"
require "tmpdir"

module RailsFormal
  # Proof-carrying specifications, safe incremental verification, and the
  # machine-readable contract used by an AI agent. The module never upgrades a
  # conditional result to an unconditional one and never lets an agent approve
  # its own specification change.
  #
  # A proof is not trusted because a JSON document says `kernel_checked: true`.
  # The proof must point at a real Lean extraction artifact produced by
  # `tools/extract_theorem_evidence.lean`; the extraction records the fully
  # qualified name, the pretty-printed type, the axiom closure, and the defining
  # module. The Ruby side re-checks the artifact digest, theorem identity,
  # proposition, axioms, source module, and the spec/implementation/contract/
  # toolchain hashes that the proof and approval claim.
  module ProofCarrying
    LEVELS = %w[S0 S1 S2 S3 S4 S5].freeze
    RANK = LEVELS.each_with_index.to_h.freeze
    class InvalidSpec < ArgumentError; end
    class UnsafeChange < ArgumentError; end

    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    PROOF_STRENGTHS = %w[full_equivalence refinement invariant finite].freeze
    EVIDENCE_KINDS = %w[runtime test generated_pbt model_check proof document artifact].freeze
    IMPLEMENTATION_STATUSES = %w[passed failed not_run].freeze
    ASSUMPTION_KINDS = %w[type db_enforced approval_required proved observed llm_hypothesis].freeze
    NORMATIVE_PATTERNS = [
      "rails_formal/assurance/**/*",
      "**/*contract*.json",
      "Rails/**/*.lean",
      "vendor/ruby-lean/books/Books/TypeSoundness/**/*.lean"
    ].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/
    PROJECT_TRUST_ROOT = File.expand_path("../..", __dir__).freeze
    TEXT_EXTENSIONS = %w[.rb .json .md .lean .yml .yaml .lock .txt .py .qnt .toml .rbs .sh .mmd .c .h].freeze
    EQUIVALENCE_CLAIM_KIND = "rails_formal_equivalence_claim"
    EQUIVALENCE_CLAIM_SCHEMA = 1
    KERNEL_LOG_KIND = "rails_formal_equivalence_kernel_log"
    KERNEL_LOG_SCHEMA = 1
    KERNEL_CHECKER = "rails_formal_equivalence_kernel_checker"
    KERNEL_RUNNER = "lean4-kernel"
    EQUIVALENCE_SEMANTICS = %w[total_function_equality].freeze
    EQUIVALENCE_OBSERVATION_SCOPES = %w[all_inputs].freeze
    EQUIVALENCE_INPUT_KINDS = %w[all_values_of_type].freeze
    CACHE_SCHEMA_VERSION = 3
    CACHE_OUTPUT_SCHEMA_VERSION = 1
    CACHE_KIND = "rails_formal_incremental_cache"
    CACHE_OUTPUT_KIND = "rails_formal_cache_output"
    CACHE_RUNNER_PROVENANCE = %w[trusted_runner independent_recheck].freeze
    CHANGE_VERIFICATION_KIND = "rails_formal_change_verification"
    CHANGE_VERIFICATION_SCHEMA = 2
    CHANGE_RUNNER_PROVENANCE = %w[trusted_runner independent_recheck].freeze
    LEAN_IDENTIFIER_PATTERN = /\A[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\z/

    module_function

    # Hash the canonical LF form of text evidence. Git may check the same file
    # out with CRLF on Windows and LF on Linux; the binding must not depend on
    # the checkout platform.
    def digest_file(path)
      data = File.binread(path)
      name = File.basename(path.to_s)
      if TEXT_EXTENSIONS.include?(File.extname(name).downcase) || %w[lean-toolchain Gemfile.lock VERSION].include?(name)
        data = data.gsub("\r\n", "\n")
      end
      Digest::SHA256.hexdigest(data)
    end

    # Peak resident set size of the current process, in kilobytes. The value is
    # measured from the OS, not estimated from Ruby heap counters: Linux reads
    # VmHWM, macOS calls getrusage(2), and Windows asks psapi for
    # PeakWorkingSetSize. A host that exposes none returns nil so a measurement
    # gate fails instead of recording a fabricated zero.
    def peak_rss_kb
      case RbConfig::CONFIG["host_os"].to_s
      when /linux/
        value = File.read("/proc/self/status")[/^VmHWM:\s+(\d+)\s+kB/, 1]
        value&.to_i
      when /darwin/
        require "fiddle"
        libc = Fiddle.dlopen(nil)
        getrusage = Fiddle::Function.new(libc["getrusage"], [Fiddle::TYPE_INT, Fiddle::TYPE_VOIDP],
                                         Fiddle::TYPE_INT)
        buffer = Fiddle::Pointer.malloc(256)
        return nil unless getrusage.call(0, buffer).zero?

        long = Fiddle::SIZEOF_LONG
        bytes = buffer[2 * long, long].unpack1(long == 8 ? "q" : "l")
        bytes / 1024
      when /mswin|mingw/
        require "fiddle"
        kernel32 = Fiddle.dlopen("kernel32")
        psapi = Fiddle.dlopen("psapi")
        get_current_process = Fiddle::Function.new(kernel32["GetCurrentProcess"], [], Fiddle::TYPE_VOIDP)
        get_process_memory_info = Fiddle::Function.new(
          psapi["GetProcessMemoryInfo"],
          [Fiddle::TYPE_VOIDP, Fiddle::TYPE_VOIDP, Fiddle::TYPE_LONG],
          Fiddle::TYPE_INT
        )
        buffer = Fiddle::Pointer.malloc(72)
        buffer[0, 4] = [72].pack("L")
        return nil if get_process_memory_info.call(get_current_process.call, buffer, 72).zero?

        size_t_format = Fiddle::SIZEOF_VOIDP == 8 ? "Q" : "L"
        buffer[8, Fiddle::SIZEOF_VOIDP].unpack1(size_t_format) / 1024
      end
    rescue StandardError
      nil
    end

    # Compute the hash binding a property's proof, implementation, and approval
    # must all cite. Any edit to the specification text, a declared
    # implementation file, a contract, or the toolchain invalidates the binding.
    def compute_binding(property, root: Dir.pwd)
      implementation_files = Array(property.dig("implementation", "files")).sort
      implementation_hashes = implementation_files.to_h do |path|
        [path, file_digest(path, root)]
      end
      contract = property["contract"]
      contract_path = contract.is_a?(Hash) ? contract["path"] : contract
      equivalence = equivalence_claim_binding(property, root)
      {
        "commit" => property.dig("binding", "commit"),
        "spec_sha256" => Digest::SHA256.hexdigest(JSON.generate([
          property.fetch("descriptive_spec"), property.fetch("normative_spec")
        ])),
        "implementation_sha256" => implementation_files.empty? ? nil : Digest::SHA256.hexdigest(
          JSON.generate(implementation_hashes.sort.to_h)
        ),
        "contract_sha256" => contract_path ? file_digest(contract_path, root) : nil,
        "toolchain_sha256" => toolchain_digest(root),
        "equivalence_claim_sha256" => equivalence && equivalence.fetch("claim_sha256"),
        "expected_proposition_sha256" => equivalence && equivalence.fetch("expected_proposition_sha256"),
        "kernel_log_sha256" => kernel_log_digest(property),
        "implementation_files" => implementation_hashes
      }
    end

    # JSON.parse on older supported json gems accepts duplicate keys and keeps
    # one value. Security-sensitive run and trust inputs must be unambiguous.
    def parse_unique_json(bytes, label)
      text = bytes.dup.force_encoding(Encoding::UTF_8)
      raise InvalidSpec, "#{label} is not valid UTF-8" unless text.valid_encoding?

      scopes = []
      index = 0
      while index < text.length
        char = text[index]
        if char == '"'
          finish = index + 1
          escaped = false
          while finish < text.length
            current = text[finish]
            if escaped
              escaped = false
            elsif current == "\\"
              escaped = true
            elsif current == '"'
              break
            end
            finish += 1
          end
          token_end = [finish + 1, text.length].min
          following = token_end
          following += 1 while following < text.length && text[following].match?(/\s/)
          if text[following] == ":" && !scopes.empty?
            key = JSON.parse(text[index...token_end])
            keys = scopes.last
            raise InvalidSpec, "#{label} contains duplicate JSON key #{key.inspect}" if keys.key?(key)

            keys[key] = true
          end
          index = token_end
          next
        elsif char == "{"
          scopes << {}
        elsif char == "}"
          scopes.pop
        end
        index += 1
      end
      JSON.parse(text)
    rescue JSON::ParserError => error
      raise InvalidSpec, "#{label} is invalid JSON: #{error.message}"
    end

    def strict_json_file(path, label)
      raise InvalidSpec, "#{label} is missing: #{path}" unless File.file?(path) && !File.symlink?(path)
      absolute = File.expand_path(path)
      raise InvalidSpec, "#{label} resolves through a link" unless File.realpath(absolute) == absolute

      parse_unique_json(File.binread(absolute), label)
    rescue SystemCallError => error
      raise InvalidSpec, "cannot read #{label}: #{error.message}"
    end

    # The trust root is located beside this library in the checked-in project.
    # A caller-supplied evidence root, spec, or run record cannot replace it.
    def project_trusted_runner_policy
      path = File.join(PROJECT_TRUST_ROOT, "rails_formal/assurance/trusted_runners.json")
      policy = strict_json_file(path, "project trusted-runner policy")
      unless policy.is_a?(Hash) && policy["schema_version"] == 1 &&
             policy["kind"] == "rails_formal_trusted_runners" && policy["runners"].is_a?(Array) &&
             !policy["runners"].empty? && policy["runners"].all? do |runner|
               runner.is_a?(Hash) && runner["id"].is_a?(String) && !runner["id"].empty? &&
                 runner["public_key"].is_a?(String) && runner["allowed_evidence_kinds"].is_a?(Array)
             end && policy["runners"].map { |runner| runner["id"] }.uniq.length == policy["runners"].length
        raise InvalidSpec, "project trusted-runner policy has an unsupported schema"
      end
      policy
    end

    def resolve_local_run_file(path, root, label)
      raise InvalidSpec, "#{label} path must be a nonempty string" unless path.is_a?(String) && !path.empty?
      root_path = File.realpath(root)
      absolute = File.expand_path(path, root_path)
      raise InvalidSpec, "#{label} escapes the evidence root" unless absolute.start_with?("#{root_path}/")
      raise InvalidSpec, "#{label} is missing or a symlink: #{path}" unless File.file?(absolute) && !File.symlink?(absolute)
      raise InvalidSpec, "#{label} resolves through a link: #{path}" unless File.realpath(absolute) == absolute

      absolute
    rescue SystemCallError => error
      raise InvalidSpec, "cannot resolve #{label}: #{error.message}"
    end

    def ruby_test_argv?(record)
      argv = record["argv"]
      return false unless argv.is_a?(Array) && argv.all? { |arg| arg.is_a?(String) }

      ruby_index = if ruby_executable?(argv[0])
                     0
                   elsif argv[0].is_a?(String) && File.basename(argv[0]).downcase == "bundle" &&
                         argv[1] == "exec" && ruby_executable?(argv[2])
                     2
                   end
      return false unless ruby_index
      return false unless argv.last == record["input"] && record["input"].to_s.end_with?("_test.rb")

      options = argv[(ruby_index + 1)...-1]
      index = 0
      while index < options.length
        option = options[index]
        if option == "-I"
          return false unless options[index + 1].is_a?(String) && !options[index + 1].empty?
          index += 2
        elsif option.start_with?("-I") && option.length > 2
          index += 1
        elsif option == "--seed" && options[index + 1].to_s.match?(/\A\d+\z/)
          index += 2
        elsif option.match?(/\A--seed=\d+\z/)
          index += 1
        elsif %w[-w --disable-gems].include?(option)
          index += 1
        else
          return false
        end
      end
      true
    end

    def ruby_executable?(value)
      return false unless value.is_a?(String)

      %w[ruby ruby.exe].include?(File.basename(value.tr("\\", "/")).downcase)
    end

    # A full-equivalence proof is not allowed to nominate its own proposition.
    # The approved claim names the formal specification, the implementation
    # AST, the evaluation semantics, the observation scope, the allowed input
    # domain, and any assumptions. This method reads that claim and constructs
    # the expected proposition from those declarations.
    def kernel_log_digest(property)
      proof = property["proof"]
      return nil unless proof.is_a?(Hash) && proof["strength"] == "full_equivalence"

      digest = proof.dig("kernel", "log", "sha256").to_s
      digest.match?(HASH_PATTERN) ? digest : nil
    end

    def equivalence_claim_binding(property, root)
      proof = property["proof"]
      return nil unless proof.is_a?(Hash) && proof["equivalence_claim"].is_a?(Hash)

      reference = proof.fetch("equivalence_claim")
      path = reference["path"].to_s
      digest = reference["sha256"].to_s
      raise InvalidSpec, "equivalence claim path and digest are required" if path.empty?
      raise InvalidSpec, "equivalence claim has no SHA-256 digest" unless digest.match?(HASH_PATTERN)

      absolute = File.expand_path(path, root)
      raise InvalidSpec, "equivalence claim is missing: #{path}" unless
        absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
      raise InvalidSpec, "equivalence claim digest is stale: #{path}" unless digest_file(absolute) == digest

      claim = JSON.parse(File.read(absolute, encoding: "utf-8"))
      verify_equivalence_claim_document!(claim, property, root)
      expected = equivalence_expected_proposition(claim)
      {
        "path" => path,
        "claim_sha256" => digest,
        "expected_proposition" => expected,
        "expected_proposition_sha256" => Digest::SHA256.hexdigest(normalize_proposition(expected)),
        "claim" => claim
      }
    rescue Errno::ENOENT
      raise InvalidSpec, "cannot read the equivalence claim: #{path}"
    end

    def verify_equivalence_claim_document!(claim, property, root)
      raise InvalidSpec, "equivalence claim must be an object" unless claim.is_a?(Hash)
      raise InvalidSpec, "not an equivalence claim" unless claim["kind"] == EQUIVALENCE_CLAIM_KIND
      raise InvalidSpec, "equivalence claim schema is unsupported" unless claim["schema_version"] == EQUIVALENCE_CLAIM_SCHEMA
      raise InvalidSpec, "equivalence claim belongs to #{claim['property'].inspect}, not #{property['id'].inspect}" unless
        claim["property"] == property.fetch("id")
      target = claim["target_commit"].to_s
      raise InvalidSpec, "equivalence claim must name its target commit" unless target.match?(COMMIT_PATTERN)

      spec = claim.fetch("spec")
      implementation = claim.fetch("implementation")
      theorem = claim.fetch("theorem")
      semantics = claim.fetch("semantics")
      [spec, implementation, theorem, semantics].each do |block|
        raise InvalidSpec, "equivalence claim blocks must be objects" unless block.is_a?(Hash)
      end

      spec_source = claim_source!(spec, root, "spec")
      implementation_source = claim_source!(implementation, root, "implementation")
      theorem_source = claim_source!(theorem, root, "theorem")
      claim_function!(spec["function"], spec_source.fetch("module"), "spec function")
      claim_function!(implementation.fetch("function"), implementation_source.fetch("module"), "implementation function")
      ast = implementation["ast"]
      raise InvalidSpec, "implementation AST declaration is required" unless ast.is_a?(Hash)
      raise InvalidSpec, "implementation AST must be a named Lean definition set" unless
        ast["format"] == "lean_named_definitions"
      unless ast["function"] == implementation["function"]
        raise InvalidSpec, "implementation AST function does not match the approved implementation function"
      end

      theorem_name = theorem["name"].to_s
      claim_function!(theorem_name, theorem_source.fetch("module"), "theorem")
      verify_claim_theorem_declaration!(theorem_name, theorem_source.fetch("absolute"))

      observations = semantics["observations"]
      raise InvalidSpec, "equivalence claim needs at least one observation" unless
        observations.is_a?(Array) && !observations.empty?
      observations.each_with_index do |observation, index|
        raise InvalidSpec, "observation #{index} must be an object" unless observation.is_a?(Hash)
        claim_function!(observation["spec_function"], spec_source.fetch("module"), "observation spec function")
        claim_function!(observation["implementation_function"], implementation_source.fetch("module"),
                        "observation implementation function")
      end

      raise InvalidSpec, "unsupported equivalence semantics #{semantics['kind'].inspect}" unless
        EQUIVALENCE_SEMANTICS.include?(semantics["kind"])
      raise InvalidSpec, "unsupported equivalence semantics version" unless semantics["version"] == 1
      raise InvalidSpec, "equivalence observation scope must be one of #{EQUIVALENCE_OBSERVATION_SCOPES.join(', ')}" unless
        EQUIVALENCE_OBSERVATION_SCOPES.include?(semantics["observation_scope"])
      allowed = semantics["allowed_inputs"]
      raise InvalidSpec, "allowed input domain is required" unless allowed.is_a?(Hash)
      raise InvalidSpec, "unsupported allowed input kind #{allowed['kind'].inspect}" unless
        EQUIVALENCE_INPUT_KINDS.include?(allowed["kind"])
      claim_function!(allowed["type"], "", "allowed input type")
      assumptions = Array(semantics["assumptions"])
      assumptions.each { |assumption| claim_function!(assumption, "", "equivalence assumption") }

      {
        "claim" => claim,
        "spec_source" => spec_source,
        "implementation_source" => implementation_source,
        "theorem_source" => theorem_source,
        "theorem_name" => theorem_name
      }
    end

    def claim_source!(block, root, label)
      path = block["source"].to_s
      digest = block["sha256"].to_s
      raise InvalidSpec, "#{label} source path and digest are required" if path.empty?
      raise InvalidSpec, "#{label} source has no SHA-256 digest" unless digest.match?(HASH_PATTERN)
      absolute = File.expand_path(path, root)
      raise InvalidSpec, "#{label} source is missing: #{path}" unless
        absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
      actual = digest_file(absolute)
      raise InvalidSpec, "#{label} source digest is stale: #{path}" unless actual == digest

      module_name = path.sub(/\.lean\z/, "").tr("/", ".")
      raise InvalidSpec, "#{label} source is not a Lean module path" unless path.end_with?(".lean")
      unless block["module"] == module_name
        raise InvalidSpec, "#{label} module #{block['module'].inspect} does not match #{module_name.inspect}"
      end

      { "path" => path, "sha256" => actual, "module" => module_name, "absolute" => absolute }
    end

    PRIMITIVE_LEAN_TYPES = %w[Nat Int Bool String].freeze

    def claim_function!(name, module_name, label)
      text = name.to_s
      unless text.match?(LEAN_IDENTIFIER_PATTERN) && (text.include?(".") || PRIMITIVE_LEAN_TYPES.include?(text))
        raise InvalidSpec, "#{label} must be a fully qualified Lean identifier: #{text.inspect}"
      end
      unless module_name.to_s.empty? || text.start_with?("#{module_name}.")
        raise InvalidSpec, "#{label} #{text} is not declared in #{module_name}"
      end

      text
    end

    def verify_claim_theorem_declaration!(name, source_path)
      short = name.split(".").last
      text = File.read(source_path, encoding: "utf-8")
      pattern = /(?:^|\n)\s*(?:private\s+)?(?:theorem|lemma)\s+#{Regexp.escape(short)}\b/
      raise InvalidSpec, "theorem #{name} is not declared in its approved source" unless text.match?(pattern)
    end

    # Construct the expected proposition from the approved claim. This is the
    # only source of the expected statement; the proof JSON's `proposition`
    # field is compared to this value and is never trusted on its own.
    def equivalence_expected_proposition(claim)
      semantics = claim.fetch("semantics")
      allowed = semantics.fetch("allowed_inputs")
      binder = semantics.fetch("binder", "input").to_s
      raise InvalidSpec, "equivalence binder must be a simple Lean identifier" unless
        binder.match?(/\A[A-Za-z_][A-Za-z0-9_']*\z/)
      input_type = claim_function!(allowed.fetch("type"), "", "allowed input type")
      assumptions = Array(semantics["assumptions"]).map do |assumption|
        claim_function!(assumption, "", "equivalence assumption")
      end
      equalities = Array(semantics.fetch("observations")).map do |observation|
        "#{claim_function!(observation.fetch('spec_function'), '', 'observation spec function')} #{binder} = " \
          "#{claim_function!(observation.fetch('implementation_function'), '', 'observation implementation function')} #{binder}"
      end
      core = if equalities.length == 1
        equalities.first
      else
        equalities.map { |equality| "(#{equality})" }.join(" ∧ ")
      end
      premises = assumptions.map { |assumption| "#{assumption} #{binder}" }
      body = (premises + [core]).join(" → ")
      "∀ (#{binder} : #{input_type}), #{body}"
    end

    def build(document, root: Dir.pwd, live: false, lean_root: nil)
      properties = document.fetch("properties")
      raise InvalidSpec, "properties must be a nonempty array" unless properties.is_a?(Array) && !properties.empty?

      rows = properties.map { |property| build_property(property, root, live: live, lean_root: lean_root || root) }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_proof_carrying_spec",
        "workflow" => document.fetch("workflow"),
        "properties" => rows,
        "trust_base" => document.fetch("trust_base", []),
        "assurance_chain" => {
          "toolchain_sha256" => rows.first.fetch("binding").fetch("toolchain_sha256"),
          "properties" => rows.to_h do |row|
            [row.fetch("id"), {
              "binding" => row.fetch("binding"),
              "assumptions" => row.fetch("assumption_closure"),
              "model_safety" => row.fetch("model_safety"),
              "implementation_safety" => row.fetch("implementation_safety"),
              "unverified_segments" => row.fetch("unverified_segments")
            }]
          end
        },
        "status" => if rows.all? { |row| row.fetch("status") == "proved" }
          "proved"
        elsif rows.any? { |row| row.fetch("status") == "invalid" }
          "invalid"
        else
          "conditional"
        end,
        "weakest_level" => rows.map { |row| row.fetch("level") }.min_by { |level| RANK.fetch(level) },
        "unverified" => rows.reject { |row| row.fetch("status") == "proved" }.map { |row| row.fetch("id") },
        "limitations" => [
          "A proof-carrying entry binds the named artifacts; it does not prove that the natural-language requirement is the right requirement.",
          "Model-level safety and implementation safety remain separate statuses.",
          "Changing an approved normative specification invalidates the approval even if tests still pass.",
          "S5 is reserved for a kernel-checked full-equivalence proof with a complete hash binding; a refinement or invariant proof never earns S5."
        ]
      }
    end

    def build_property(property, root, live: false, lean_root: root)
      %w[id descriptive_spec normative_spec evidence assumptions approval].each do |key|
        raise InvalidSpec, "property is missing #{key}" unless property.key?(key)
      end
      id = property.fetch("id")
      raise InvalidSpec, "property #{id}: descriptive and normative specs must be separate" if
        property.fetch("descriptive_spec") == property.fetch("normative_spec") && !property["allow_same_spec"]

      binding = compute_binding(property, root: root)
      raise InvalidSpec, "property #{id}: binding.commit is required" unless
        binding["commit"].to_s.match?(COMMIT_PATTERN)

      evidence = Array(property.fetch("evidence"))
      raise InvalidSpec, "property #{id}: evidence must not be empty" if evidence.empty?

      evidence = evidence.map { |item| hashed_evidence(item, root) }
      extraction = nil
      proof = property["proof"]
      if proof
        proof_status = verify_proof_binding(proof, binding, root, live: live, property_id: id,
                                            lean_root: lean_root)
        extraction = proof_status["extraction"]
      else
        proof_status = { "status" => "absent", "kernel_checked" => false, "strength" => nil }
      end

      assumptions, assumption_closure = verify_assumptions(property.fetch("assumptions"), binding, root, extraction, live: live)
      implementation = verify_implementation(property["implementation"] || { "status" => "not_run" }, binding, root)
      approval = verify_approval(property.fetch("approval"), binding, root)

      unsupported_assumptions = assumptions.reject { |assumption| assumption["unconditional"] }
      level = assurance_level(proof_status, implementation, approval, unsupported_assumptions, binding)
      status = property_status(level, evidence, approval, unsupported_assumptions)
      {
        "id" => id,
        "descriptive_spec" => property.fetch("descriptive_spec"),
        "normative_spec" => property.fetch("normative_spec"),
        "assumptions" => assumptions,
        "assumption_closure" => assumption_closure,
        "evidence" => evidence,
        "proof" => proof_status,
        "implementation" => implementation,
        "approval" => approval,
        "binding" => binding,
        "model_safety" => {
          "status" => proof_status.fetch("kernel_checked") ? "proved" : "unproved",
          "strength" => proof_status["strength"],
          "theorem" => proof_status["theorem"],
          "axioms" => proof_status["axioms"]
        },
        "implementation_safety" => {
          "status" => implementation["status"],
          "run_verified" => implementation["run_verified"],
          "bound_to_commit" => implementation["commit"] == binding["commit"]
        },
        "unverified_segments" => unverified_segments(proof_status, implementation, binding, unsupported_assumptions),
        "level" => level,
        "status" => status,
        "conditional_on" => unsupported_assumptions.map { |assumption| assumption["text"] } +
          level_blockers(proof_status, implementation, approval, binding),
        "boundary" => property["boundary"]
      }
    end

    def hashed_evidence(item, root)
      path = item.fetch("path")
      absolute = File.expand_path(path, root)
      exists = absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
      actual = exists ? digest_file(absolute) : nil
      raise InvalidSpec, "evidence #{path} is missing" unless exists
      raise InvalidSpec, "evidence #{path} has no SHA-256 digest" unless item["sha256"].to_s.match?(HASH_PATTERN)
      raise InvalidSpec, "evidence #{path} has a stale digest" if actual != item["sha256"]

      kind = item.fetch("kind", "artifact")
      raise InvalidSpec, "evidence #{path}: unknown kind #{kind.inspect}" unless EVIDENCE_KINDS.include?(kind)
      raise InvalidSpec, "evidence #{path}: commit is required" unless item["commit"].to_s.match?(COMMIT_PATTERN)

      item.merge("exists" => true, "sha256" => actual, "kind" => kind)
    end

    def verify_proof_binding(proof, binding, root, live: false, property_id: nil, lean_root: root)
      raise InvalidSpec, "proof must be an object" unless proof.is_a?(Hash)

      name = proof["theorem"].to_s
      raise InvalidSpec, "proof theorem must be a fully qualified Lean name" unless name.include?(".") && !name.match?(/\s/)

      strength = proof["strength"].to_s
      raise InvalidSpec, "proof strength must be one of #{PROOF_STRENGTHS.join(', ')}" unless PROOF_STRENGTHS.include?(strength)

      full_equivalence = strength == "full_equivalence"
      kernel = nil
      claim_binding = nil
      if full_equivalence
        raise InvalidSpec, "proof strength full_equivalence requires an approved equivalence claim" unless
          proof["equivalence_claim"].is_a?(Hash) && property_id
        claim_binding = equivalence_claim_binding({ "id" => property_id, "proof" => proof }, root)
        claim = claim_binding.fetch("claim")
        unless claim["target_commit"] == binding["commit"]
          raise InvalidSpec, "equivalence claim targets commit #{claim['target_commit'].inspect}, not #{binding['commit'].inspect}"
        end
        unless claim.dig("theorem", "name") == name && claim.dig("theorem", "source") == proof["source"]
          raise InvalidSpec, "proof theorem/source do not match the approved equivalence claim"
        end
        expected = claim_binding.fetch("expected_proposition")
        expected_sha = claim_binding.fetch("expected_proposition_sha256")
        if proof["proposition"] && normalize_proposition(proof["proposition"]) != normalize_proposition(expected)
          raise InvalidSpec, "proof proposition does not match the independently constructed expected proposition"
        end
        if proof["proposition_sha256"] && proof["proposition_sha256"] != expected_sha
          raise InvalidSpec, "proof proposition digest does not match the independently constructed expected proposition"
        end

        evidence = verify_theorem_evidence(
          name: name, extraction: proof["extraction"],
          proposition: nil, proposition_sha256: nil,
          axioms: proof["axioms"], source: proof["source"], root: root,
          require_proposition: false
        )
        kernel = verify_kernel_evidence(proof, binding, claim_binding, evidence, root, live: live,
                                        lean_root: lean_root)
      else
        if proof["equivalence_claim"]
          raise InvalidSpec, "an equivalence claim is only valid for a full_equivalence proof"
        end
        evidence = verify_theorem_evidence(
          name: name, extraction: proof["extraction"],
          proposition: proof["proposition"], proposition_sha256: proof["proposition_sha256"],
          axioms: proof["axioms"], source: proof["source"], root: root
        )
      end

      cross_check_live_extraction!(name, evidence, root, lean_root: lean_root) if live
      source = proof.fetch("source").to_s
      absolute_source = File.expand_path(source, root)
      if proof["source_sha256"]
        raise InvalidSpec, "proof source digest is stale: #{source}" unless proof["source_sha256"] == evidence.fetch("source_sha256")
      end

      if proof["kind"] == "generated"
        raise InvalidSpec, "generated proof needs a generator" unless proof["generator"].to_s.strip != ""
        raise InvalidSpec, "generated proof source is not a Lean file" unless source.end_with?(".lean")
        raise InvalidSpec, "generated proof source does not declare #{name.split('.').last}" unless
          File.read(absolute_source, encoding: "utf-8").match?(
            /(?:^|\n)\s*(?:private\s+)?(?:theorem|lemma)\s+#{Regexp.escape(name.split('.').last)}\b/
          )
      elsif proof["kind"] != "lean"
        raise InvalidSpec, "proof kind must be lean or generated"
      end

      verify_binding_fields!(proof, binding, "proof")
      {
        "status" => proof["kind"] == "generated" ? "generated" : "verified",
        "kernel_checked" => full_equivalence ? kernel.fetch("valid") : true,
        "kernel_replay" => full_equivalence ? kernel.fetch("replay") : "not_required",
        "live_kernel_replay" => full_equivalence ? kernel.fetch("live_replayed") : false,
        "s5_eligible" => full_equivalence && kernel.fetch("s5_eligible"),
        "strength" => strength,
        "theorem" => name,
        "proposition_sha256" => full_equivalence ? claim_binding.fetch("expected_proposition_sha256") :
          evidence.fetch("proposition_sha256"),
        "axioms" => evidence.fetch("axioms"),
        "module" => evidence.fetch("record").fetch("module"),
        "source" => source,
        "source_sha256" => evidence.fetch("source_sha256"),
        "extraction" => evidence.fetch("artifact"),
        "equivalence_claim" => claim_binding && {
          "path" => claim_binding.fetch("path"),
          "sha256" => claim_binding.fetch("claim_sha256"),
          "expected_proposition" => claim_binding.fetch("expected_proposition"),
          "expected_proposition_sha256" => claim_binding.fetch("expected_proposition_sha256")
        },
        "kernel" => kernel,
        "commit" => proof["commit"],
        "generator" => proof["generator"]
      }
    end

    # The kernel log is produced by a real Lean elaboration of the embedded
    # approved source. It records the elaborated theorem type, the expected
    # proposition, the definitional-equality result, and the axiom closure. The
    # live replay re-runs this check in the current environment; a saved log
    # alone may support a conditional level, but never S5.
    def verify_kernel_evidence(proof, binding, claim_binding, evidence, root, live: false, lean_root: root)
      kernel = proof["kernel"]
      raise InvalidSpec, "a full_equivalence proof requires a kernel evidence block" unless kernel.is_a?(Hash)
      raise InvalidSpec, "kernel checker must be #{KERNEL_CHECKER}" unless kernel["checker"] == KERNEL_CHECKER
      replay = kernel["replay"].to_s
      unless %w[live saved].include?(replay)
        raise InvalidSpec, "kernel replay must be live or saved"
      end

      log_ref = kernel["log"]
      raise InvalidSpec, "kernel log path and digest are required" unless log_ref.is_a?(Hash)
      log_path = log_ref["path"].to_s
      log_digest = log_ref["sha256"].to_s
      raise InvalidSpec, "kernel log has no SHA-256 digest" unless log_digest.match?(HASH_PATTERN)
      absolute_log = File.expand_path(log_path, root)
      raise InvalidSpec, "kernel log is missing: #{log_path}" unless
        absolute_log.start_with?("#{File.expand_path(root)}/") && File.file?(absolute_log)
      raise InvalidSpec, "kernel log digest is stale: #{log_path}" unless digest_file(absolute_log) == log_digest
      unless binding["kernel_log_sha256"] == log_digest
        raise InvalidSpec, "kernel log is not part of the approved property binding"
      end
      log = JSON.parse(File.read(absolute_log, encoding: "utf-8"))
      raise InvalidSpec, "not an equivalence kernel log" unless log["kind"] == KERNEL_LOG_KIND
      raise InvalidSpec, "equivalence kernel log schema is unsupported" unless log["schema_version"] == KERNEL_LOG_SCHEMA
      raise InvalidSpec, "kernel log checker is #{log['checker'].inspect}" unless log["checker"] == KERNEL_CHECKER
      raise InvalidSpec, "kernel log runner is #{log['runner'].inspect}" unless log["runner"] == KERNEL_RUNNER
      unless log["theorem"] == proof["theorem"] && log["user_written"] == true
        raise InvalidSpec, "kernel log does not describe the claimed user-written theorem"
      end
      unless log["definitional_equality"] == true
        raise InvalidSpec, "the elaborated theorem type is not definitionally equal to the expected proposition"
      end
      unless normalize_proposition(log["theorem_type"]) == normalize_proposition(evidence.fetch("type"))
        raise InvalidSpec, "kernel log theorem type disagrees with the extraction artifact"
      end
      unless normalize_proposition(log["expected_proposition"]) == normalize_proposition(claim_binding.fetch("expected_proposition"))
        raise InvalidSpec, "kernel log expected proposition disagrees with the approved claim"
      end
      unless log["theorem_type_sha256"] == Digest::SHA256.hexdigest(normalize_proposition(log["theorem_type"]))
        raise InvalidSpec, "kernel log theorem type digest is inconsistent"
      end
      unless log["expected_proposition_sha256"] == claim_binding.fetch("expected_proposition_sha256")
        raise InvalidSpec, "kernel log expected proposition digest is inconsistent"
      end
      unless Array(log["axioms"]).map(&:to_s).sort == evidence.fetch("axioms").sort
        raise InvalidSpec, "kernel log axiom closure disagrees with the extraction artifact"
      end
      disallowed = Array(log["axioms"]).map(&:to_s).sort - STANDARD_AXIOMS
      raise InvalidSpec, "kernel log contains disallowed axioms: #{disallowed.join(', ')}" unless disallowed.empty?

      expected_lean = File.read(File.join(root, "lean-toolchain"), encoding: "utf-8").strip.split(":").last.to_s.sub(/\Av/, "")
      unless log.dig("toolchain", "lean") == expected_lean && kernel.dig("toolchain", "lean") == expected_lean
        raise InvalidSpec, "kernel log was not produced by the pinned Lean toolchain"
      end
      dependencies = {
        "claim_sha256" => claim_binding.fetch("claim_sha256"),
        "spec_source_sha256" => claim_binding.fetch("claim").dig("spec", "sha256"),
        "implementation_source_sha256" => claim_binding.fetch("claim").dig("implementation", "sha256"),
        "theorem_source_sha256" => claim_binding.fetch("claim").dig("theorem", "sha256"),
        "toolchain_sha256" => binding["toolchain_sha256"]
      }
      unless log["dependencies"] == dependencies
        raise InvalidSpec, "kernel log is not bound to the approved claim, sources, and toolchain"
      end
      unless log["target_commit"] == binding["commit"] && kernel["target_commit"] == binding["commit"]
        raise InvalidSpec, "kernel log is bound to a different target commit"
      end
      unless kernel["claim_sha256"] == log["claim_sha256"]
        raise InvalidSpec, "kernel block claim digest disagrees with the kernel log"
      end
      unless kernel["theorem_type_sha256"] == log["theorem_type_sha256"]
        raise InvalidSpec, "kernel block theorem type digest disagrees with the kernel log"
      end
      unless kernel["expected_proposition_sha256"] == log["expected_proposition_sha256"]
        raise InvalidSpec, "kernel block expected proposition digest disagrees with the kernel log"
      end
      unless Array(kernel["axioms"]).map(&:to_s).sort == Array(log["axioms"]).map(&:to_s).sort
        raise InvalidSpec, "kernel block axiom closure disagrees with the kernel log"
      end

      live_replayed = false
      if live
        live_log = run_equivalence_kernel_check(
          claim: claim_binding.fetch("claim"),
          claim_sha256: claim_binding.fetch("claim_sha256"),
          expected: claim_binding.fetch("expected_proposition"),
          theorem: proof["theorem"].to_s,
          root: root,
          lean_root: lean_root,
          commit: binding["commit"],
          toolchain_sha256: binding["toolchain_sha256"]
        )
        %w[theorem theorem_type expected_proposition definitional_equality].each do |field|
          unless normalize_proposition(live_log[field]) == normalize_proposition(log[field])
            raise InvalidSpec, "live kernel replay disagrees about #{field}"
          end
        end
        unless Array(live_log["axioms"]).sort == Array(log["axioms"]).sort &&
               live_log["theorem_type_sha256"] == log["theorem_type_sha256"] &&
               live_log["expected_proposition_sha256"] == log["expected_proposition_sha256"]
          raise InvalidSpec, "live kernel replay disagrees about the axiom closure or type digests"
        end
        live_replayed = true
      end

      claim_assumptions = Array(claim_binding.fetch("claim").dig("semantics", "assumptions")).map(&:to_s)
      {
        "valid" => true,
        "replay" => live_replayed ? "live" : replay,
        "live_replayed" => live_replayed,
        "claim_assumptions" => claim_assumptions,
        "s5_eligible" => live_replayed && claim_assumptions.empty?,
        "log" => { "path" => log_path, "sha256" => log_digest },
        "theorem_type" => log["theorem_type"],
        "theorem_type_sha256" => log["theorem_type_sha256"],
        "expected_proposition" => log["expected_proposition"],
        "expected_proposition_sha256" => log["expected_proposition_sha256"],
        "axioms" => log["axioms"],
        "dependencies" => dependencies
      }
    end

    # Run the Lean kernel checker over the approved source. In the default
    # embedded mode the source files are compiled as part of the check, so a
    # changed specification or implementation is elaborated rather than read
    # from a prebuilt module.
    def run_equivalence_kernel_check(claim:, claim_sha256:, expected:, theorem:, root:, commit:,
                                     toolchain_sha256:, lean_root: nil)
      lean_root ||= root
      config = claim["kernel"].is_a?(Hash) ? claim["kernel"] : {}
      mode = config.fetch("mode", "embedded_source")
      unless %w[embedded_source import_module].include?(mode)
        raise InvalidSpec, "unsupported equivalence kernel mode #{mode.inspect}"
      end
      sources = [claim.dig("spec", "source"), claim.dig("implementation", "source"), claim.dig("theorem", "source")]
        .compact.uniq
      unless sources.all? { |path| path.to_s.end_with?(".lean") }
        raise InvalidSpec, "equivalence sources must be Lean files"
      end
      module_names = sources.map { |path| path.sub(/\.lean\z/, "").tr("/", ".") }
      imports = Array(config["imports"]).map(&:to_s)
      if mode == "import_module" && imports.empty?
        imports = module_names
      end
      if mode == "embedded_source" && sources.any? { |path| File.read(File.expand_path(path, root), encoding: "utf-8").match?(/^\s*import\s/m) }
        raise InvalidSpec, "embedded_source requires self-contained Lean files without imports; use import_module"
      end

      Dir.mktmpdir("equivalence-kernel") do |directory|
        checker_path = File.join(directory, "equivalence_check.lean")
        response_path = File.join(directory, "kernel_log.json")
        source_text = +"import Lean\n"
        if mode == "import_module"
          imports.each { |name| source_text << "import #{name}\n" }
        else
          sources.each do |path|
            source_text << File.read(File.expand_path(path, root), encoding: "utf-8") << "\n"
          end
        end
        checker_template = <<~LEAN
          open Lean Meta

          abbrev expectedProposition : Prop :=
            #{expected}

          #eval show MetaM Unit from do
            let some responsePath ← IO.getEnv "EQUIVALENCE_KERNEL_RESPONSE"
              | throwError "EQUIVALENCE_KERNEL_RESPONSE is not set"
            let env ← getEnv
            let theoremName : Name := `__THEOREM__
            let info ← match env.find? theoremName with
              | some (.thmInfo info) => pure info
              | some _ => throwError s!"not a theorem: {theoremName}"
              | none => throwError s!"theorem not found: {theoremName}"
            let expected ← whnf (mkConst ``expectedProposition)
            let definitional ← withTransparency .all (isDefEq expected info.type)
            let axioms ← collectAxioms theoremName
            let moduleName := ((env.getModuleIdxFor? theoremName).map fun idx => env.header.moduleNames[idx.toNat]!).getD Name.anonymous
            let userWritten := (← findDeclarationRanges? theoremName).isSome
            let typeStr := (← Meta.ppExpr info.type).pretty
            let expectedStr := (← Meta.ppExpr expected).pretty
            let response := Json.mkObj [
              ("schema_version", Json.num 1),
              ("kind", Json.str "rails_formal_equivalence_kernel_log"),
              ("checker", Json.str "rails_formal_equivalence_kernel_checker"),
              ("runner", Json.str "lean4-kernel"),
              ("theorem", Json.str theoremName.toString),
              ("theorem_module", Json.str moduleName.toString),
              ("user_written", Json.bool userWritten),
              ("theorem_type", Json.str typeStr),
              ("expected_proposition", Json.str expectedStr),
              ("definitional_equality", Json.bool definitional),
              ("axioms", Json.arr (axioms.toList.map (fun n => Json.str n.toString)).toArray),
              ("toolchain", Json.mkObj [("lean", Json.str Lean.versionString)])
            ]
            IO.FS.writeFile responsePath (Json.pretty response ++ "\\n")
        LEAN
        source_text << checker_template.gsub("__THEOREM__", theorem)
        File.write(checker_path, source_text)
        env = { "EQUIVALENCE_KERNEL_RESPONSE" => response_path }
        stdout, stderr, status = Open3.capture3(env, "lake", "env", "lean", checker_path, chdir: lean_root)
        unless status.success? && File.file?(response_path)
          raise InvalidSpec, "live Lean kernel check failed for #{theorem}: #{stderr.empty? ? stdout : stderr}"
        end
        log = JSON.parse(File.read(response_path, encoding: "utf-8"))
        log["theorem_type_sha256"] = Digest::SHA256.hexdigest(normalize_proposition(log.fetch("theorem_type")))
        log["expected_proposition_sha256"] = Digest::SHA256.hexdigest(normalize_proposition(log.fetch("expected_proposition")))
        log["claim_sha256"] = claim_sha256
        log["target_commit"] = commit
        log["dependencies"] = {
          "claim_sha256" => claim_sha256,
          "spec_source_sha256" => claim.dig("spec", "sha256"),
          "implementation_source_sha256" => claim.dig("implementation", "sha256"),
          "theorem_source_sha256" => claim.dig("theorem", "sha256"),
          "toolchain_sha256" => toolchain_sha256
        }
        log
      end
    end

    # Verify a theorem claim against a Lean extraction artifact. This is shared
    # with the assurance ledger so both paths enforce the same fully qualified
    # name, type, axiom, and source-module rules.
    def verify_theorem_evidence(name:, extraction:, proposition:, proposition_sha256:, axioms:, source:, root:,
                                require_proposition: true)
      raise InvalidSpec, "theorem name must be fully qualified" unless
        name.to_s.include?(".") && !name.to_s.match?(/\s/)
      artifact, document = load_extraction(extraction, root)
      record = Array(document["theorems"]).find { |item| item["name"] == name }
      raise InvalidSpec, "proof extraction has no theorem named #{name}" unless record
      raise InvalidSpec, "theorem #{name} is not a user-written declaration" unless record["user_written"] == true

      declared_axioms = Array(axioms).map(&:to_s).sort
      actual_axioms = Array(record.fetch("axioms")).map(&:to_s).sort
      raise InvalidSpec, "theorem #{name}: declared axioms #{declared_axioms.inspect} do not match " \
                         "the kernel closure #{actual_axioms.inspect}" unless declared_axioms == actual_axioms
      disallowed = actual_axioms - STANDARD_AXIOMS
      raise InvalidSpec, "theorem #{name} depends on disallowed axioms: #{disallowed.join(', ')}" unless disallowed.empty?

      actual_type = normalize_proposition(record.fetch("type"))
      if proposition
        declared_type = normalize_proposition(proposition)
        raise InvalidSpec, "theorem #{name} proves a different proposition" unless declared_type == actual_type
      end
      if proposition_sha256
        raise InvalidSpec, "theorem #{name} proves a different proposition" unless
          proposition_sha256 == Digest::SHA256.hexdigest(actual_type)
      end
      if require_proposition
        raise InvalidSpec, "theorem #{name}: proposition or proposition_sha256 is required" unless
          proposition || proposition_sha256
      end

      source = source.to_s
      expected_module = source.sub(/\.lean\z/, "").tr("/", ".")
      raise InvalidSpec, "theorem #{name} is declared in #{record.fetch('module')}, not #{expected_module}" unless
        record.fetch("module") == expected_module
      absolute_source = File.expand_path(source, root)
      raise InvalidSpec, "proof source is missing: #{source}" unless
        absolute_source.start_with?("#{File.expand_path(root)}/") && File.file?(absolute_source)

      {
        "artifact" => artifact,
        "record" => record,
        "type" => actual_type,
        "proposition_sha256" => Digest::SHA256.hexdigest(actual_type),
        "axioms" => actual_axioms,
        "source_sha256" => digest_file(absolute_source)
      }
    rescue Errno::ENOENT
      raise InvalidSpec, "cannot read the Lean toolchain file: lean-toolchain"
    end

    # Re-run the Lean extractor and compare its record with the checked-in
    # artifact. This turns a hand-written extraction JSON into a detectable
    # fabrication instead of a trusted proof claim.
    def cross_check_live_extraction!(name, evidence, root, lean_root: nil)
      lean_root ||= root
      Dir.mktmpdir("proof-carrying-live") do |directory|
        output = File.join(directory, "theorem_evidence.json")
        stdout, stderr, status = Open3.capture3(
          "ruby", File.join(lean_root, "tools/extract_theorem_evidence.rb"),
          "--theorems", name, "--output", output, chdir: lean_root
        )
        raise InvalidSpec, "live Lean extraction failed for #{name}: #{stderr.empty? ? stdout : stderr}" unless status.success?

        live = JSON.parse(File.read(output, encoding: "utf-8")).fetch("theorems").first
        expected = evidence.fetch("record")
        unless live["name"] == name && live["module"] == expected["module"] &&
               live["user_written"] == true
          raise InvalidSpec, "live Lean extraction disagrees about the theorem identity: #{name}"
        end
        unless live["axioms"].sort == expected["axioms"].sort
          raise InvalidSpec, "live Lean extraction disagrees about the axiom closure: #{name}"
        end
        unless normalize_proposition(live["type"]) == normalize_proposition(expected["type"])
          raise InvalidSpec, "live Lean extraction disagrees about the theorem type: #{name}"
        end
      end
    end

    def load_extraction(extraction, root)
      raise InvalidSpec, "proof extraction path and digest are required" unless extraction.is_a?(Hash)
      path = extraction["path"].to_s
      digest = extraction["sha256"].to_s
      raise InvalidSpec, "proof extraction has no SHA-256 digest" unless digest.match?(HASH_PATTERN)
      absolute = File.expand_path(path, root)
      raise InvalidSpec, "proof extraction is missing: #{path}" unless
        absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
      raise InvalidSpec, "proof extraction digest is stale: #{path}" unless
        digest_file(absolute) == digest
      document = JSON.parse(File.read(absolute, encoding: "utf-8"))
      raise InvalidSpec, "not a theorem extraction artifact" unless document["kind"] == "rails_formal_theorem_evidence"
      raise InvalidSpec, "theorem extraction schema is unsupported" unless document["schema_version"] == 1

      expected_lean = File.read(File.join(root, "lean-toolchain"), encoding: "utf-8").strip.split(":").last.to_s.sub(/\Av/, "")
      actual_lean = document.dig("toolchain", "lean").to_s
      raise InvalidSpec, "theorem extraction used Lean #{actual_lean}, expected #{expected_lean}" unless
        actual_lean == expected_lean
      [{ "path" => path, "sha256" => digest, "lean" => actual_lean }, document]
    end

    def verify_assumptions(assumptions, binding, root, extraction, live: false)
      rows = Array(assumptions).map do |assumption|
        kind = assumption.fetch("kind")
        raise InvalidSpec, "unknown assumption kind #{kind.inspect}" unless ASSUMPTION_KINDS.include?(kind)
        if assumption["unconditional"] == true && kind != "proved"
          raise InvalidSpec, "assumption #{kind.inspect} cannot promote itself to unconditional"
        end
        unconditional = kind == "proved"
        if unconditional
          raise InvalidSpec, "assumption kind=proved requires a theorem extraction proof" unless assumption["proof"].is_a?(Hash)

          verify_proof_binding(assumption.fetch("proof"), binding, root, live: live)
        end
        assumption.merge("unconditional" => unconditional)
      end
      closure = {
        "proved" => rows.select { |row| row["unconditional"] }.map { |row| row["text"] },
        "conditional" => rows.reject { |row| row["unconditional"] }.map { |row| row["text"] },
        "kinds" => rows.map { |row| row["kind"] }.tally,
        "proved_without_theorem" => rows.count { |row| row["unconditional"] && extraction.nil? && row["proof"].nil? },
        "unverified" => rows.reject { |row| row["unconditional"] }.map { |row| row["text"] }
      }
      [rows, closure]
    end

    def verify_implementation(implementation, binding, root)
      status = implementation.fetch("status", "not_run")
      unless IMPLEMENTATION_STATUSES.include?(status)
        raise InvalidSpec, "unknown implementation status #{status.inspect}"
      end
      return implementation.merge("run_verified" => false, "commit" => nil) unless status == "passed"

      raise InvalidSpec, "implementation.status=passed requires declared files" unless
        implementation["files"].is_a?(Array) && !implementation["files"].empty?
      raise InvalidSpec, "implementation files changed after the binding was computed" unless
        implementation["files"].sort == binding["implementation_files"].keys.sort &&
          binding["implementation_files"].values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }

      run = implementation["run"]
      raise InvalidSpec, "implementation.status=passed requires a run artifact" unless run.is_a?(Hash)
      path = run["path"]
      digest = run["sha256"]
      raise InvalidSpec, "implementation run has no SHA-256 digest" unless
        digest.is_a?(String) && digest.match?(HASH_PATTERN)
      absolute = resolve_local_run_file(path, root, "implementation run artifact")
      raise InvalidSpec, "implementation run artifact digest is stale: #{path}" unless
        digest_file(absolute) == digest

      record = strict_json_file(absolute, "implementation run record")
      unless record.is_a?(Hash) && record["kind"] == "rails_formal_run_evidence" &&
             record["result"] == "passed" && record["exit_code"].instance_of?(Integer) &&
             record["exit_code"].eql?(0) && record["dirty_worktree"] == false &&
             record["inputs_unchanged"] == true
        raise InvalidSpec, "implementation run did not pass with an exact clean execution result"
      end
      raise InvalidSpec, "implementation run is for commit #{record['commit'].inspect}, not #{binding['commit'].inspect}" unless
        record["commit"] == binding["commit"]
      raise InvalidSpec, "implementation run used a different implementation binding" unless
        record["binding_sha256"] == binding["implementation_sha256"]
      raise InvalidSpec, "implementation run input must be separate from the implementation files" if
        binding["implementation_files"].key?(record["input"])
      raise InvalidSpec, "implementation run input digest is invalid" unless
        record["input_sha256"].is_a?(String) && record["input_sha256"].match?(HASH_PATTERN)
      input_absolute = resolve_local_run_file(record["input"], root, "implementation test input")
      raise InvalidSpec, "implementation test input changed after execution" unless
        digest_file(input_absolute) == record["input_sha256"]
      dependencies = record["dependencies"]
      unless dependencies.is_a?(Hash) && dependencies.all? do |file, sha|
        file.is_a?(String) && sha.is_a?(String) && sha.match?(HASH_PATTERN) &&
          digest_file(resolve_local_run_file(file, root, "implementation run dependency")) == sha
      end
        raise InvalidSpec, "implementation run has a missing or changed dependency"
      end
      unless binding["implementation_files"].all? do |file, sha|
        dependencies[file] == sha
      end
        raise InvalidSpec, "implementation run did not bind every declared implementation file as a dependency"
      end
      if binding["equivalence_claim_sha256"]
        unless record["equivalence_claim_sha256"] == binding["equivalence_claim_sha256"]
          raise InvalidSpec, "implementation run used a different equivalence claim"
        end
        unless record["expected_proposition_sha256"] == binding["expected_proposition_sha256"]
          raise InvalidSpec, "implementation run used a different expected proposition"
        end
      elsif record.key?("equivalence_claim_sha256") || record.key?("expected_proposition_sha256")
        raise InvalidSpec, "implementation run cites an unbound equivalence claim or proposition"
      end
      raise InvalidSpec, "implementation run command is empty" unless
        record["command"].is_a?(String) && !record["command"].strip.empty?
      raise InvalidSpec, "implementation run must execute its bound Ruby test input directly" unless
        ruby_test_argv?(record)

      require_relative "assurance" unless defined?(RailsFormal::Assurance)
      result = RailsFormal::Assurance.structured_result(record)
      unless result.is_a?(Hash) && result["status"] == "passed" &&
             result["runs"].is_a?(Integer) && result["runs"].positive? &&
             result["assertions"].is_a?(Integer) && result["assertions"].positive? &&
             result["skips"].eql?(0) && result["failures"].eql?(0) && result["errors"].eql?(0)
        raise InvalidSpec, "implementation run has a failed, missing, or skipped structured result"
      end
      attestation_ref = run["attestation"]
      unless attestation_ref.is_a?(Hash) && attestation_ref.keys.sort == %w[path sha256] &&
             attestation_ref["sha256"].is_a?(String) && attestation_ref["sha256"].match?(HASH_PATTERN)
        raise InvalidSpec, "implementation run requires a detached trusted-runner attestation"
      end
      attestation_path = resolve_local_run_file(attestation_ref["path"], root, "implementation attestation")
      raise InvalidSpec, "implementation attestation digest is stale" unless
        digest_file(attestation_path) == attestation_ref["sha256"]
      attestation = strict_json_file(attestation_path, "implementation attestation")
      trust = project_trusted_runner_policy
      context = RailsFormal::Assurance::Context.new(
        root: root, contracts: {}, trust: trust, attestations: [attestation],
        issue_states: nil, git: nil
      )
      item = { "path" => path, "sha256" => digest }
      payload = RailsFormal::Assurance.verify_attestation!(
        { "number" => "proof-carrying" }, "implementation", item, record, context, "run"
      )
      expected_payload = {
        "artifact_path" => path,
        "artifact_sha256" => digest,
        "artifact_kind" => "rails_formal_run_evidence",
        "command" => record["command"],
        "commit" => record["commit"],
        "exit_code" => record["exit_code"],
        "input" => record["input"],
        "input_sha256" => record["input_sha256"],
        "binding_sha256" => record["binding_sha256"],
        "equivalence_claim_sha256" => record["equivalence_claim_sha256"],
        "expected_proposition_sha256" => record["expected_proposition_sha256"],
        "dependencies" => record["dependencies"],
        "environment_artifacts" => record["environment_artifacts"],
        "dirty_worktree" => record["dirty_worktree"],
        "structured_result" => result
      }
      expected_payload.each do |field, value|
        raise InvalidSpec, "implementation attestation does not bind #{field}" unless payload[field].eql?(value)
      end

      implementation.merge(
        "run_verified" => true,
        "commit" => record["commit"],
        "run_artifact_sha256" => digest,
        "command" => record["command"]
      )
    rescue StandardError => error
      raise unless defined?(RailsFormal::Assurance::InvalidAssurance) &&
                   error.is_a?(RailsFormal::Assurance::InvalidAssurance)

      raise InvalidSpec, error.message
    end

    def verify_approval(approval, binding, root)
      return approval.merge("valid" => false) unless approval["status"] == "approved"

      raise InvalidSpec, "approval needs a reviewer and reason" if
        approval["reviewer"].to_s.strip.empty? || approval["reason"].to_s.strip.empty?
      expires_at = begin
        Time.iso8601(approval.fetch("expires_at").to_s)
      rescue ArgumentError, KeyError
        nil
      end
      raise InvalidSpec, "approval needs a valid expires_at" unless expires_at
      raise InvalidSpec, "approval is stale" unless expires_at > Time.now.utc

      verify_binding_fields!(approval, binding, "approval")
      approval.merge("valid" => true, "expires_at" => expires_at.utc.iso8601)
    end

    def verify_binding_fields!(document, binding, label)
      {
        "commit" => "commit",
        "spec_sha256" => "spec_sha256",
        "implementation_sha256" => "implementation_sha256",
        "contract_sha256" => "contract_sha256",
        "toolchain_sha256" => "toolchain_sha256",
        "equivalence_claim_sha256" => "equivalence_claim_sha256",
        "expected_proposition_sha256" => "expected_proposition_sha256",
        "kernel_log_sha256" => "kernel_log_sha256"
      }.each do |field, binding_field|
        expected = binding[binding_field]
        if expected.nil?
          raise InvalidSpec, "#{label} cites #{field} but the property has no such binding" if document[field]
          next
        end
        unless document[field] == expected
          raise InvalidSpec, "#{label} is not bound to the current #{field} (stale or altered input)"
        end
      end
    end

    def assurance_level(proof, implementation, approval, unsupported_assumptions, binding)
      return "S0" unless approval["valid"]

      level = if proof.fetch("kernel_checked") && proof["s5_eligible"] &&
          implementation["status"] == "passed" && proof["strength"] == "full_equivalence" &&
          binding_complete?(binding) && binding["equivalence_claim_sha256"].to_s.match?(HASH_PATTERN) &&
          binding["expected_proposition_sha256"].to_s.match?(HASH_PATTERN) &&
          binding["kernel_log_sha256"].to_s.match?(HASH_PATTERN) && unsupported_assumptions.empty?
        "S5"
      elsif proof.fetch("kernel_checked")
        "S4"
      elsif implementation["status"] == "passed"
        "S2"
      else
        "S1"
      end
      level = [level, "S3"].min_by { |candidate| RANK.fetch(candidate) } unless unsupported_assumptions.empty?
      level
    end

    def binding_complete?(binding)
      %w[spec_sha256 implementation_sha256 contract_sha256 toolchain_sha256].all? do |field|
        binding[field].to_s.match?(HASH_PATTERN)
      end
    end

    def property_status(level, evidence, approval, unsupported_assumptions)
      if level == "S5"
        "proved"
      elsif evidence.all? { |item| item["exists"] } && approval["valid"]
        "conditional"
      else
        "invalid"
      end
    end

    def level_blockers(proof, implementation, approval, binding)
      blockers = []
      blockers << "proof strength #{proof['strength']} is not a full equivalence proof" unless
        proof["strength"] == "full_equivalence"
      if proof["strength"] == "full_equivalence" && !proof["s5_eligible"]
        if Array(proof.dig("kernel", "claim_assumptions")).empty?
          blockers << "the full-equivalence proof has no successful live kernel replay"
        else
          blockers << "the equivalence claim has unproved assumptions"
        end
      end
      blockers << "implementation status is #{implementation['status']}" unless implementation["status"] == "passed"
      %w[implementation_sha256 contract_sha256 toolchain_sha256].each do |field|
        blockers << "missing #{field}" unless binding[field].to_s.match?(HASH_PATTERN)
      end
      if proof["strength"] == "full_equivalence"
        %w[equivalence_claim_sha256 expected_proposition_sha256 kernel_log_sha256].each do |field|
          blockers << "missing #{field}" unless binding[field].to_s.match?(HASH_PATTERN)
        end
      end
      blockers << "approval is not valid" unless approval["valid"]
      blockers
    end

    def unverified_segments(proof, implementation, binding, unsupported_assumptions)
      segments = []
      segments << "no kernel-checked proof" unless proof["kernel_checked"]
      if proof["strength"] == "full_equivalence" && !proof["s5_eligible"]
        if Array(proof.dig("kernel", "claim_assumptions")).empty?
          segments << "full-equivalence proof has no successful live kernel replay"
        else
          segments << "equivalence claim assumptions are not proved"
        end
      end
      segments << "proof is #{proof['strength']}, not full equivalence" unless proof["strength"] == "full_equivalence"
      segments << "implementation is #{implementation['status']}, not a verified passed run" unless implementation["status"] == "passed"
      segments << "contract hash is missing" unless binding["contract_sha256"].to_s.match?(HASH_PATTERN)
      segments << "implementation hash is missing" unless binding["implementation_sha256"].to_s.match?(HASH_PATTERN)
      segments << "unsupported assumptions: #{unsupported_assumptions.map { |item| item['text'] }.join('; ')}" unless
        unsupported_assumptions.empty?
      segments
    end

    def normalize_proposition(text)
      text.to_s.gsub(/\s+/, " ").strip
    end

    def file_digest(path, root)
      absolute = File.expand_path(path.to_s, root)
      return nil unless absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)

      digest_file(absolute)
    end

    def toolchain_digest(root)
      paths = %w[lean-toolchain lake-manifest.json tools/quint/package.json tools/quint/package-lock.json]
      hashes = paths.to_h { |path| [path, file_digest(path, root)] }
      return nil if hashes.values.any?(&:nil?)

      Digest::SHA256.hexdigest(JSON.generate(hashes.sort.to_h))
    end

    # Legacy caller helper. Authorization no longer uses change-declared files
    # or before-hashes; the protected baseline/target Git tree is authoritative.
    def change_digest(change, root: Dir.pwd)
      files = Array(change["files"]).sort
      inferred = files.select { |path| ChangeAuthorization.normative_path?(path) }
      normative_files = (Array(change["normative_files"]) + inferred).uniq.sort
      after = normative_files.to_h { |path| [path, file_digest(path, root)] }
      Digest::SHA256.hexdigest(JSON.generate({
        "property" => change["property"], "commit" => change["commit"].to_s,
        "files" => files, "normative_files" => normative_files,
        "before_hashes" => change["before_hashes"], "after_hashes" => after,
        "contract_sha256" => change["contract_sha256"], "toolchain_sha256" => change["toolchain_sha256"]
      }))
    end

    # An agent may propose a change, but it may not weaken or replace an
    # approved normative specification without an authenticated human approval
    # bound to the actual Git diff. The change payload's `files`,
    # `before_hashes`, `normative_spec_changed`, and `weakening` fields are
    # auxiliary: they are recorded but never used to decide whether a normative
    # change occurred.
    def authorize_change(change, approvals:, root: Dir.pwd, trusted_reviewers: [], now: Time.now.utc,
                         baseline: nil, target: nil, reviewer_keys: {}, trusted_runners: [],
                         require_clean: true)
      ChangeAuthorization.authorize(
        change, approvals: approvals, root: root, trusted_reviewers: trusted_reviewers, now: now,
        baseline: baseline, target: target, reviewer_keys: reviewer_keys,
        trusted_runners: trusted_runners, require_clean: require_clean
      )
    end

    module ChangeAuthorization
      module_function

      EXTRA_NORMATIVE_PATTERNS = [
        "FORMAL_BOUNDARIES.json",
        "rails_formal/schemas/**/*",
        "rails_example/formal/*.json",
        "**/generated_*"
      ].freeze
      # A change that matches neither a normative pattern nor an ordinary
      # implementation path is unclassified. Unclassified changes require a
      # human approval because the classifier cannot prove they are harmless.
      IMPLEMENTATION_PATTERNS = [
        "app/**/*",
        "lib/**/*",
        "spec/**/*",
        "test/**/*",
        "rails_example/app/**/*",
        "rails_example/config/**/*",
        "rails_example/db/**/*",
        "rails_example/spec/**/*",
        "rails_example/test/**/*"
      ].freeze
      # A human approval is only independent when the reviewer is not the
      # proposer, the target commit's author/committer, an automated identity,
      # or the verification runner itself. Names and e-mails are both checked.
      PROPOSER_KEYS = %w[proposer proposed_by].freeze
      AUTOMATION_REVIEWER_PATTERN = /
        \[bot\] |
        (?:^|[^a-z0-9])(?:system|ci|bot|automated|auto|agent|assistant|model|automation|
          machine|scheduler|runner|github-actions|dependabot|renovate)(?:[^a-z0-9]|$) |
        service[-_ ]?account
      /ix

      def authorize(change, approvals:, root:, trusted_reviewers:, now:, baseline:, target:,
                    reviewer_keys:, trusted_runners:, require_clean:)
        raise UnsafeChange, "change must be an object" unless change.is_a?(Hash)
        property = change["property"].to_s
        raise UnsafeChange, "change must declare its property" if property.strip.empty?

        baseline_ref = baseline || change["baseline_commit"] || change["baseline_ref"] || change["baseline"]
        raise UnsafeChange, "change must cite a protected baseline commit or ref" if baseline_ref.to_s.strip.empty?
        target_ref = target || change["target_commit"] || change["commit"]
        raise UnsafeChange, "change must cite a target commit or ref" if target_ref.to_s.strip.empty?

        baseline_commit = resolve_commit(root, baseline_ref)
        target_commit = resolve_commit(root, target_ref)
        head_commit = resolve_commit(root, "HEAD")
        unless target_commit == head_commit
          raise UnsafeChange, "target commit #{target_commit} is not the checked-out HEAD #{head_commit}"
        end
        declared_commit = change["commit"].to_s
        if !declared_commit.empty? && !COMMIT_PATTERN.match?(declared_commit)
          raise UnsafeChange, "change commit must be a hex commit"
        end
        if !declared_commit.empty? && !target_commit.downcase.start_with?(declared_commit.downcase)
          raise UnsafeChange, "change commit #{declared_commit} does not match the target #{target_commit}"
        end
        if require_clean
          dirty = git(root, "status", "--porcelain=v1", "--untracked-files=all")
          raise UnsafeChange, "working tree is dirty or has untracked files" unless dirty.strip.empty?
        end

        changes = diff_changes(root, baseline_commit, target_commit)
        raise UnsafeChange, "the target commit has no changes against the baseline" if changes.empty?
        normative_changes = changes.select { |item| item["normative"] }
        unclassified_changes = changes.select { |item| item["unclassified"] }
        diff_sha = diff_digest(root, baseline_commit, target_commit)
        context = change_context(change)
        if !normative_changes.empty? || !unclassified_changes.empty? || change["weakening"] == true
          %w[spec_sha256 contract_sha256 toolchain_sha256].each do |field|
            unless context[field].to_s.match?(HASH_PATTERN)
              raise UnsafeChange, "normative changes require a current #{field} in the change context"
            end
          end
        end
        verification = verify_change_verification(
          change.fetch("verification"), property: property, baseline_commit: baseline_commit,
          target_commit: target_commit, diff_sha256: diff_sha, root: root,
          trusted_runners: trusted_runners
        )
        spec_changed = !normative_changes.empty? || !unclassified_changes.empty? || change["weakening"] == true
        authorization = authorization_digest(
          property: property, baseline_commit: baseline_commit, target_commit: target_commit,
          diff_sha256: diff_sha, normative_changes: normative_changes + unclassified_changes,
          context: context, verification_sha256: verification.fetch("sha256")
        )
        approval = nil
        if spec_changed
          independence = reviewer_independence(
            change: change, root: root, target_commit: target_commit, verification: verification
          )
          approval = find_approval(
            approvals, property: property, baseline_commit: baseline_commit, target_commit: target_commit,
            diff_sha256: diff_sha, authorization_sha256: authorization, verification_sha256: verification.fetch("sha256"),
            context: context, reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers, now: now,
            independence: independence
          )
        end

        {
          "authorized" => true,
          "property" => property,
          "review_route" => spec_changed ? "normative_spec" : "implementation",
          "human_approval" => spec_changed,
          "normative_changed" => !normative_changes.empty?,
          "baseline_commit" => baseline_commit,
          "target_commit" => target_commit,
          "baseline_tree" => git(root, "rev-parse", "#{baseline_commit}^{tree}").strip,
          "target_tree" => git(root, "rev-parse", "#{target_commit}^{tree}").strip,
          "diff_sha256" => diff_sha,
          "change_sha256" => authorization,
          "normative_changes" => normative_changes.map { |item| change_summary(item) },
          "unclassified_changes" => unclassified_changes.map { |item| change_summary(item) },
          "implementation_changes" => (changes - normative_changes - unclassified_changes).map { |item| change_summary(item) },
          "auxiliary_claims" => {
            "declared_files" => Array(change["files"]),
            "declared_files_match_actual" => Array(change["files"]).sort == changes.map { |item| item["path"] }.sort,
            "before_hashes_ignored" => true,
            "normative_spec_changed_flag_ignored" => true,
            "weakening_flag_used_only_to_require_review" => change["weakening"] == true
          },
          "verification" => verification,
          "approval" => approval && {
            "reviewer" => approval["reviewer"],
            "reviewer_authenticated" => true,
            "expires_at" => approval["expires_at"],
            "issued_at" => approval["issued_at"]
          },
          "files" => changes.map { |item| item["path"] },
          "reverification_required" => spec_changed || !normative_changes.empty?,
          "context" => context
        }
      end

      def git(root, *args)
        stdout, stderr, status = Open3.capture3("git", "-C", root, *args)
        raise UnsafeChange, "git #{args.join(' ')} failed: #{stderr.strip}" unless status.success?

        stdout
      end

      def resolve_commit(root, ref)
        out = git(root, "rev-parse", "--verify", "#{ref}^{commit}").strip
        raise UnsafeChange, "cannot resolve commit #{ref.inspect}" unless out.match?(/\A[0-9a-f]{40}\z/)

        out
      rescue UnsafeChange
        raise
      rescue StandardError => error
        raise UnsafeChange, "cannot resolve commit #{ref.inspect}: #{error.message}"
      end

      def normative_path?(path)
        patterns = NORMATIVE_PATTERNS + EXTRA_NORMATIVE_PATTERNS
        patterns.any? { |pattern| File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB) }
      end

      def implementation_path?(path)
        IMPLEMENTATION_PATTERNS.any? do |pattern|
          File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB)
        end
      end

      def classify_paths(paths)
        return "normative" if paths.any? { |path| normative_path?(path) }
        return "implementation" if paths.all? { |path| implementation_path?(path) }

        "unclassified"
      end

      def diff_changes(root, baseline, target)
        output = git(root, "diff", "--name-status", "--find-renames", "--find-copies",
                     "--diff-filter=ACDMRTUXB", baseline, target)
        output.split(/\r?\n/).map(&:strip).reject(&:empty?).flat_map do |line|
          fields = line.split("\t")
          status = fields.shift.to_s
          next [] if fields.empty?

          paths = fields
          record = {
            "status" => status[0],
            "path" => paths.last,
            "old_path" => paths.length > 1 ? paths.first : nil,
            "paths" => paths
          }
          record["classification"] = classify_paths(paths)
          record["normative"] = record["classification"] == "normative"
          record["unclassified"] = record["classification"] == "unclassified"
          [record]
        end
      end

      def change_summary(record)
        {
          "status" => record["status"],
          "path" => record["path"],
          "old_path" => record["old_path"],
          "classification" => record["classification"],
          "normative" => record["normative"]
        }
      end

      def diff_digest(root, baseline, target)
        raw = git(root, "diff", "--binary", "--no-ext-diff", "--find-renames", baseline, target)
        Digest::SHA256.hexdigest(raw.gsub("\r\n", "\n"))
      end

      def change_context(change)
        raw = change["context"].is_a?(Hash) ? change["context"] : {}
        {
          "spec_sha256" => raw["spec_sha256"] || change["spec_sha256"],
          "contract_sha256" => raw["contract_sha256"] || change["contract_sha256"],
          "toolchain_sha256" => raw["toolchain_sha256"] || change["toolchain_sha256"]
        }
      end

      def authorization_digest(property:, baseline_commit:, target_commit:, diff_sha256:,
                               normative_changes:, context:, verification_sha256:)
        Digest::SHA256.hexdigest(JSON.generate({
          "property" => property,
          "baseline_commit" => baseline_commit,
          "target_commit" => target_commit,
          "diff_sha256" => diff_sha256,
          "normative_changes" => normative_changes.map { |item| change_summary(item) },
          "context" => context,
          "verification_sha256" => verification_sha256
        }))
      end

      def verify_change_verification(verification, property:, baseline_commit:, target_commit:,
                                     diff_sha256:, root:, trusted_runners:)
        raise UnsafeChange, "change has no verification evidence object" unless verification.is_a?(Hash)
        artifact = verification["artifact"].to_s
        digest = verification["sha256"].to_s
        raise UnsafeChange, "verification artifact path is required" if artifact.empty?
        raise UnsafeChange, "verification artifact has no SHA-256 digest" unless digest.match?(HASH_PATTERN)
        absolute = File.expand_path(artifact, root)
        unless absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
          raise UnsafeChange, "verification artifact is missing: #{artifact}"
        end
        actual_digest = RailsFormal::ProofCarrying.digest_file(absolute)
        raise UnsafeChange, "verification artifact digest is stale" unless actual_digest == digest

        record = begin
          JSON.parse(File.read(absolute, encoding: "utf-8"))
        rescue JSON::ParserError
          raise UnsafeChange, "verification artifact is not JSON"
        end
        unless record["kind"] == CHANGE_VERIFICATION_KIND
          raise UnsafeChange, "verification artifact is not a change verification record"
        end
        unless record["schema_version"] == CHANGE_VERIFICATION_SCHEMA
          raise UnsafeChange, "verification artifact schema is unsupported"
        end
        status = record["status"]
        unless status.is_a?(Hash) && status["result"] == "passed" && status["exit_code"].to_i.zero? &&
               status["skipped"] == false
          raise UnsafeChange, "verification did not record an unskipped passing result"
        end
        runner = record["runner"]
        unless runner.is_a?(Hash) && runner["id"].to_s.strip != "" &&
               CHANGE_RUNNER_PROVENANCE.include?(runner["provenance"])
          raise UnsafeChange, "verification has no trusted runner provenance"
        end
        if !Array(trusted_runners).empty? && !Array(trusted_runners).include?(runner["id"])
          raise UnsafeChange, "verification runner #{runner['id'].inspect} is not trusted"
        end
        %w[commit property baseline_commit diff_sha256].zip(
          [target_commit, property, baseline_commit, diff_sha256]
        ).each do |field, expected|
          unless record[field] == expected
            raise UnsafeChange, "verification artifact #{field} does not match the actual change"
          end
        end

        checks = record["checks"]
        raise UnsafeChange, "verification has no check list" unless checks.is_a?(Array) && !checks.empty?
        checks.each do |check|
          unless check.is_a?(Hash) && check["status"] == "passed" &&
                 check.fetch("exit_code", 0).to_i.zero? && check["skipped"] != true
            raise UnsafeChange, "verification has a failed, skipped, or incomplete check"
          end
        end
        %w[inputs dependencies outputs].each do |field|
          values = record[field]
          unless values.is_a?(Hash) && !values.empty? &&
                 values.values.all? { |item| item.to_s.match?(HASH_PATTERN) }
            raise UnsafeChange, "verification #{field} must map files to SHA-256 digests"
          end
          values.each do |path, expected|
            actual = RailsFormal::ProofCarrying.file_digest(path, root)
            raise UnsafeChange, "verification #{field} file is missing: #{path}" if actual.nil?
            raise UnsafeChange, "verification #{field} digest is stale: #{path}" unless actual == expected
          end
        end

        {
          "artifact" => artifact,
          "sha256" => actual_digest,
          "schema_version" => record["schema_version"],
          "runner" => { "id" => runner["id"], "provenance" => runner["provenance"] },
          "checks" => checks.length,
          "commit" => record["commit"],
          "property" => record["property"],
          "diff_sha256" => record["diff_sha256"]
        }
      end

      def find_approval(approvals, property:, baseline_commit:, target_commit:, diff_sha256:,
                        authorization_sha256:, verification_sha256:, context:, reviewer_keys:,
                        trusted_reviewers:, now:, independence:)
        keys = reviewer_keys.is_a?(Hash) ? reviewer_keys : {}
        if keys.empty? && trusted_reviewers.is_a?(Hash)
          keys = trusted_reviewers
        end
        trusted = trusted_reviewers.is_a?(Hash) ? trusted_reviewers.keys : Array(trusted_reviewers)
        if keys.empty?
          raise UnsafeChange, "normative changes require authenticated reviewer keys; a reviewer name alone is not approval"
        end
        unless approvals.is_a?(Array) && !approvals.empty?
          raise UnsafeChange, "normative changes require an authenticated approval; no approvals were supplied"
        end

        errors = []
        approvals.each do |approval|
          next unless approval.is_a?(Hash)

          reviewer = approval["reviewer"].to_s
          key = keys[reviewer]
          unless key.is_a?(String) && key.length >= 16
            errors << "reviewer #{reviewer.inspect} has no trusted key"
            next
          end
          if keys.any? { |other, secret| other != reviewer && secret == key }
            errors << "reviewer key is shared across identities"
            next
          end
          unless approval["signature"].to_s.match?(HASH_PATTERN)
            errors << "reviewer #{reviewer.inspect} has no HMAC-SHA256 signature"
            next
          end
          expected_signature = OpenSSL::HMAC.hexdigest("SHA256", key, approval_payload(approval))
          unless secure_compare(expected_signature, approval["signature"].to_s)
            errors << "reviewer #{reviewer.inspect} signature is invalid"
            next
          end
          unless trusted.empty? || trusted.include?(reviewer)
            errors << "reviewer #{reviewer.inspect} is not in the trusted reviewer list"
            next
          end
          independence_error = reviewer_independence_error(approval, independence)
          if independence_error
            errors << independence_error
            next
          end
          unless approval["property"] == property && approval["kind"] == "normative_spec"
            errors << "approval is not for this property and normative change"
            next
          end
          unless approval["baseline_commit"] == baseline_commit && approval["target_commit"] == target_commit
            errors << "approval is bound to a different baseline/target commit"
            next
          end
          unless approval["diff_sha256"] == diff_sha256 && approval["change_sha256"] == authorization_sha256
            errors << "approval is bound to a different diff or change digest"
            next
          end
          unless approval["verification_sha256"] == verification_sha256
            errors << "approval is bound to a different verification artifact"
            next
          end
          context_bound = %w[spec_sha256 contract_sha256 toolchain_sha256].all? do |field|
            approval[field] && approval[field] == context[field]
          end
          unless context_bound
            errors << "approval is not bound to the current spec/contract/toolchain"
            next
          end

          issued_at = parse_time(approval["issued_at"])
          expires_at = parse_time(approval["expires_at"])
          unless issued_at && expires_at && issued_at <= now && expires_at > now
            errors << "approval is expired, not yet valid, or has invalid timestamps"
            next
          end
          if approval.fetch("revoked", false) != false || !approval["revoked_at"].to_s.strip.empty?
            errors << "approval was revoked"
            next
          end

          return approval.merge("authenticated" => true)
        end
        raise UnsafeChange, "no authenticated approval matches this change: #{errors.uniq.join('; ')}"
      end

      # Collect the identities a normative reviewer must be independent from:
      # the declared proposer, the target commit's author and committer, and
      # the verification runner that produced the evidence. A reviewer name or
      # e-mail equal to any of them is self-approval, not independent review.
      def reviewer_independence(change:, root:, target_commit:, verification:)
        fields = git(root, "show", "-s", "--format=%an%x00%ae%x00%cn%x00%ce",
                     target_commit).chomp.split("\x00", -1)
        unless fields.length == 4 && fields.all? { |value| !value.to_s.strip.empty? }
          raise UnsafeChange, "cannot read the target commit author and committer identities"
        end

        identities = [
          { "role" => "author", "name" => fields[0], "email" => fields[1] },
          { "role" => "committer", "name" => fields[2], "email" => fields[3] }
        ]
        PROPOSER_KEYS.each do |key|
          value = change[key]
          next if value.nil? || value.to_s.strip.empty?

          identities << { "role" => "proposer", "identity" => value }
        end
        runners = Array(verification.dig("runner", "id")).map(&:to_s).reject { |value| value.strip.empty? }
        { "identities" => identities, "runner_ids" => runners }
      end

      def reviewer_independence_error(approval, independence)
        reviewer = approval["reviewer"].to_s
        tokens = reviewer_identity_tokens(approval)
        return "reviewer #{reviewer.inspect} has no usable identity" if tokens.empty?
        if tokens.any? { |token| token.match?(AUTOMATION_REVIEWER_PATTERN) }
          return "reviewer #{reviewer.inspect} is an automated identity, not an independent human"
        end

        source = independence.is_a?(Hash) ? independence : {}
        excluded = Array(source["identities"]).flat_map { |identity| identity_tokens(identity) }
        excluded.concat(Array(source["runner_ids"]).flat_map { |identity| identity_tokens(identity) })
        matched = tokens & excluded.uniq
        unless matched.empty?
          return "reviewer #{reviewer.inspect} matches the proposer, target commit author/committer, " \
                 "or verification runner identity (#{matched.join(', ')})"
        end

        nil
      end

      def reviewer_identity_tokens(approval)
        tokens = identity_tokens(approval["reviewer"])
        tokens.concat(identity_tokens(approval["reviewer_name"]))
        tokens.concat(identity_tokens(approval["reviewer_email"]))
        tokens.uniq
      end

      def identity_tokens(value)
        case value
        when Hash
          value.flat_map do |key, item|
            %w[name email login id identity reviewer].include?(key.to_s) ? identity_tokens(item) : []
          end
        when Array
          value.flat_map { |item| identity_tokens(item) }
        else
          text = value.to_s.strip
          if text.empty?
            []
          else
            match = text.match(/\A(.*?)\s*<([^>]+)>\s*\z/)
            tokens = match ? [match[1], match[2]] : [text]
            tokens.map { |token| normalize_identity(token) }.reject(&:empty?)
          end
        end
      end

      def normalize_identity(value)
        value.to_s.strip.downcase.gsub(/\s+/, " ")
      end

      def approval_payload(approval)
        JSON.generate(approval.reject { |key, _value| key == "signature" }.sort.to_h)
      end

      def parse_time(value)
        return value.utc if value.is_a?(Time)

        Time.iso8601(value.to_s)
      rescue ArgumentError
        nil
      end

      def secure_compare(left, right)
        return false unless left.bytesize == right.bytesize

        OpenSSL.fixed_length_secure_compare(left, right)
      end
    end

    # Safe incremental cache. The key includes the semantics version, the
    # toolchain, every actual input/dependency digest, the contract digests,
    # the generator/checker versions, the verification scope/settings, and the
    # target. Schema 3 manifests must record passing unskipped checks, a trusted
    # runner, and structured output records. A hit re-reads every output's
    # schema/status/target and digest; legacy schemas always fall back to full
    # verification.
    module Incremental
      module_function

      # JSON.parse normally accepts duplicate object keys and silently keeps
      # the last value. Cache outputs are evidence records, so contradictory
      # fields such as `"status":"failed","status":"passed"` must not be
      # normalized into an apparently valid result before validation.
      class UniqueKeyHash < Hash
        def []=(key, value)
          raise InvalidSpec, "cache output JSON contains a duplicate object key: #{key.inspect}" if key?(key)

          super
        end
      end

      def parse_cache_json(text)
        JSON.parse(text, object_class: UniqueKeyHash, allow_duplicate_key: false)
      end

      def cache_key(semantic_version:, toolchain:, inputs:, contracts:, generator_version: nil,
                    checker_version: nil, scope: nil, settings: nil)
        raise InvalidSpec, "semantic_version is required" if semantic_version.to_s.strip.empty?
        raise InvalidSpec, "toolchain must be a nonempty object" unless toolchain.is_a?(Hash) && !toolchain.empty?
        raise InvalidSpec, "inputs must be a nonempty object" unless inputs.is_a?(Hash) && !inputs.empty?
        raise InvalidSpec, "every input needs a digest" unless inputs.values.all? { |value| value.to_s.match?(HASH_PATTERN) }
        raise InvalidSpec, "contracts must be a nonempty object" unless contracts.is_a?(Hash) && !contracts.empty?
        raise InvalidSpec, "every contract needs a digest" unless contracts.values.all? { |value| value.to_s.match?(HASH_PATTERN) }

        components = {
          "semantic_version" => semantic_version,
          "toolchain" => toolchain.sort.to_h,
          "inputs" => inputs.sort.to_h,
          "contracts" => contracts.sort.to_h
        }
        components["generator_version"] = generator_version unless generator_version.nil?
        components["checker_version"] = checker_version unless checker_version.nil?
        components["scope"] = scope unless scope.nil?
        components["settings"] = settings.sort.to_h if settings.is_a?(Hash) && !settings.empty?
        Digest::SHA256.hexdigest(JSON.generate(components))
      end

      def cache_manifest(key:, inputs:, outputs:, generator_version:, contracts:, checker_version:,
                         target:, runner:, checks:, toolchain:, semantic_version:,
                         scope:, schema_version: CACHE_SCHEMA_VERSION, settings: nil)
        unless schema_version == CACHE_SCHEMA_VERSION
          raise InvalidSpec, "cache manifests must use the current schema #{CACHE_SCHEMA_VERSION}"
        end
        unless inputs.is_a?(Hash) && !inputs.empty? && inputs.values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }
          raise InvalidSpec, "cache inputs must map to SHA-256 digests"
        end
        unless contracts.is_a?(Hash) && !contracts.empty? && contracts.values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }
          raise InvalidSpec, "cache contracts must map to SHA-256 digests"
        end
        raise InvalidSpec, "toolchain must be a nonempty object" unless toolchain.is_a?(Hash) && !toolchain.empty?
        raise InvalidSpec, "semantic_version is required" if semantic_version.to_s.strip.empty?
        raise InvalidSpec, "generator_version is required" if generator_version.to_s.strip.empty?
        raise InvalidSpec, "checker_version is required" if checker_version.to_s.strip.empty?
        raise InvalidSpec, "cache scope is required" if scope.to_s.strip.empty?
        raise InvalidSpec, "cache target must be an object" unless target.is_a?(Hash)
        raise InvalidSpec, "cache target commit is required" unless target["commit"].to_s.match?(COMMIT_PATTERN)
        raise InvalidSpec, "cache target property is required" if target["property"].to_s.strip.empty?
        raise InvalidSpec, "cache target scope must match cache scope" unless target["scope"] == scope
        raise InvalidSpec, "cache runner must be an object" unless runner.is_a?(Hash)
        raise InvalidSpec, "cache runner id is required" if runner["id"].to_s.strip.empty?
        unless CACHE_RUNNER_PROVENANCE.include?(runner["provenance"])
          raise InvalidSpec, "cache runner provenance must be one of #{CACHE_RUNNER_PROVENANCE.join(', ')}"
        end
        verify_cache_checks!(checks)

        expected_key = cache_key(
          semantic_version: semantic_version, toolchain: toolchain, inputs: inputs, contracts: contracts,
          generator_version: generator_version, checker_version: checker_version, scope: scope, settings: settings
        )
        raise InvalidSpec, "cache key does not match the declared components" unless key == expected_key

        output_records = outputs.to_h do |path, value|
          [path.to_s, cache_output_record(path.to_s, value, target: target)]
        end
        raise InvalidSpec, "cache outputs must not be empty" if output_records.empty?

        {
          "schema_version" => CACHE_SCHEMA_VERSION,
          "kind" => CACHE_KIND,
          "key" => key,
          "status" => {
            "result" => "passed", "exit_code" => 0, "skipped" => false,
            "checks" => checks.map { |check| normalize_cache_check(check) }
          },
          "generator_version" => generator_version,
          "checker_version" => checker_version,
          "semantic_version" => semantic_version,
          "scope" => scope,
          "settings" => settings,
          "toolchain" => toolchain.sort.to_h,
          "target" => target,
          "runner" => runner,
          "inputs" => inputs.sort.to_h,
          "contracts" => contracts.sort.to_h,
          "outputs" => output_records.sort.to_h
        }
      end

      def normalize_cache_check(check)
        unless check.is_a?(Hash)
          raise InvalidSpec, "cache checks must be objects"
        end
        name = check["name"].to_s
        raise InvalidSpec, "cache check name is required" if name.strip.empty?
        {
          "name" => name,
          "status" => check["status"].to_s,
          "exit_code" => check["exit_code"],
          "skipped" => check["skipped"]
        }
      end

      def verify_cache_checks!(checks)
        raise InvalidSpec, "cache checks must be a nonempty array" unless checks.is_a?(Array) && !checks.empty?

        checks.each do |check|
          normalized = normalize_cache_check(check)
          unless normalized["status"] == "passed" && normalized["exit_code"].eql?(0) && normalized["skipped"] == false
            raise InvalidSpec, "cache checks must all pass without being skipped"
          end
        end
      end

      # A cache output is a structured verification result, not an arbitrary
      # file hash. The manifest records its schema, target, and embedded success
      # status, and every reuse re-reads the content instead of trusting only
      # the digest stored beside it.
      def cache_output_record(path, value, target:)
        digest = value.is_a?(Hash) ? value["sha256"].to_s : value.to_s
        raise InvalidSpec, "cache output #{path} has no SHA-256 digest" unless digest.match?(HASH_PATTERN)
        raise InvalidSpec, "cache output is missing: #{path}" unless File.file?(path)
        actual = RailsFormal::ProofCarrying.digest_file(path)
        raise InvalidSpec, "cache output digest is stale: #{path}" unless actual == digest

        record = begin
          parse_cache_json(File.read(path, encoding: "utf-8"))
        rescue JSON::ParserError => error
          raise InvalidSpec, "cache output #{path} is not a JSON verification result: #{error.message}"
        end
        unless record.is_a?(Hash) && record["kind"] == CACHE_OUTPUT_KIND &&
               record["schema_version"] == CACHE_OUTPUT_SCHEMA_VERSION
          raise InvalidSpec, "cache output #{path} has no supported output schema"
        end
        result = cache_output_result(record)
        unless result == "passed"
          raise InvalidSpec, "cache output #{path} does not record a passed result"
        end
        if value.is_a?(Hash) && value["schema_version"] && value["schema_version"] != record["schema_version"]
          raise InvalidSpec, "cache output #{path} schema disagrees with the manifest"
        end
        unless record["target"].is_a?(Hash) &&
               record.dig("target", "commit") == target["commit"] &&
               record.dig("target", "property") == target["property"] &&
               record.dig("target", "scope") == target["scope"]
          raise InvalidSpec, "cache output #{path} belongs to a different target"
        end

        {
          "sha256" => actual,
          "kind" => CACHE_OUTPUT_KIND,
          "schema_version" => record["schema_version"],
          "status" => result,
          "target" => {
            "commit" => record.dig("target", "commit"),
            "property" => record.dig("target", "property"),
            "scope" => record.dig("target", "scope")
          }
        }
      end

      def cache_output_result(record)
        status = record["status"]
        evidence = [record]
        evidence << status if status.is_a?(Hash)
        evidence.each do |fields|
          return "failed" unless fields.fetch("skipped", false) == false
          return "failed" unless fields.fetch("exit_code", 0).eql?(0)
          return "failed" unless %w[failures errors skips].all? { |key| fields.fetch(key, 0).eql?(0) }
          runs = fields.fetch("runs", 1)
          return "failed" unless runs.is_a?(Integer) && runs.positive?
          return "failed" if fields.key?("result") && fields["result"] != "passed"
        end

        return "unknown" unless record.key?("status") || record.key?("result")
        status = status["result"] if status.is_a?(Hash)
        return "failed" if record.key?("status") && status != "passed"

        "passed"
      end

      def reusable?(entry, key, required_outputs: [], output_digests: nil,
                    expected_inputs: nil, expected_contracts: nil, expected_toolchain: nil,
                    expected_generator_version: nil, expected_checker_version: nil,
                    expected_target: nil, expected_scope: nil, expected_settings: nil,
                    trusted_runners: [])
        return { "reusable" => false, "reason" => "no cache entry" } unless entry.is_a?(Hash)
        return { "reusable" => false, "reason" => "cache key mismatch" } unless entry["key"] == key
        unless entry["schema_version"] == CACHE_SCHEMA_VERSION
          return { "reusable" => false,
                   "reason" => "legacy cache schema #{entry['schema_version'].inspect} requires full re-verification" }
        end
        return { "reusable" => false, "reason" => "cache kind is not #{CACHE_KIND}" } unless entry["kind"] == CACHE_KIND

        status = entry["status"]
        unless status.is_a?(Hash) && status["result"] == "passed" && status["exit_code"].eql?(0) &&
               status["skipped"] == false
          return { "reusable" => false, "reason" => "cached run did not record an unskipped passing result" }
        end
        begin
          verify_cache_checks!(status["checks"])
        rescue InvalidSpec
          return { "reusable" => false, "reason" => "cached checks include a failure or skip" }
        end

        if entry["generator_version"].to_s.strip.empty? || entry["checker_version"].to_s.strip.empty?
          return { "reusable" => false, "reason" => "cache entry has no generator/checker version" }
        end
        if entry["semantic_version"].to_s.strip.empty?
          return { "reusable" => false, "reason" => "cache entry has no semantic version" }
        end
        if expected_generator_version && entry["generator_version"] != expected_generator_version
          return { "reusable" => false, "reason" => "generator version changed" }
        end
        if expected_checker_version && entry["checker_version"] != expected_checker_version
          return { "reusable" => false, "reason" => "checker version changed" }
        end
        runner = entry["runner"]
        unless runner.is_a?(Hash) && runner["id"].to_s.strip != "" &&
               CACHE_RUNNER_PROVENANCE.include?(runner["provenance"])
          return { "reusable" => false, "reason" => "cache entry has no trusted runner provenance" }
        end
        if !Array(trusted_runners).empty? && !Array(trusted_runners).include?(runner["id"])
          return { "reusable" => false, "reason" => "cache runner #{runner['id'].inspect} is not trusted" }
        end

        target = entry["target"]
        unless target.is_a?(Hash) && target["commit"].to_s.match?(COMMIT_PATTERN) &&
               target["property"].to_s.strip != "" && target["scope"].to_s.strip != ""
          return { "reusable" => false, "reason" => "cache entry has no complete target binding" }
        end
        if expected_target
          %w[commit property scope].each do |field|
            return { "reusable" => false, "reason" => "cache target #{field} changed" } unless
              target[field] == expected_target[field]
          end
        end
        if entry["scope"] != target["scope"] || (expected_scope && entry["scope"] != expected_scope)
          return { "reusable" => false, "reason" => "cache verification scope changed" }
        end

        declared_inputs = entry["inputs"]
        declared_contracts = entry["contracts"]
        declared_toolchain = entry["toolchain"]
        unless declared_inputs.is_a?(Hash) && !declared_inputs.empty? &&
               declared_inputs.values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }
          return { "reusable" => false, "reason" => "cache entry has no input digests" }
        end
        unless declared_contracts.is_a?(Hash) && !declared_contracts.empty? &&
               declared_contracts.values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }
          return { "reusable" => false, "reason" => "cache entry has no contract digests" }
        end
        unless declared_toolchain.is_a?(Hash) && !declared_toolchain.empty?
          return { "reusable" => false, "reason" => "cache entry has no toolchain binding" }
        end
        if expected_inputs && expected_inputs != declared_inputs
          return { "reusable" => false, "reason" => "actual inputs differ from the cached inputs" }
        end
        if expected_contracts && expected_contracts != declared_contracts
          return { "reusable" => false, "reason" => "contracts differ from the cached contracts" }
        end
        if expected_toolchain && expected_toolchain.sort.to_h != declared_toolchain.sort.to_h
          return { "reusable" => false, "reason" => "toolchain differs from the cached toolchain" }
        end

        recomputed = cache_key(
          semantic_version: entry["semantic_version"], toolchain: declared_toolchain,
          inputs: expected_inputs || declared_inputs, contracts: expected_contracts || declared_contracts,
          generator_version: entry["generator_version"], checker_version: entry["checker_version"],
          scope: expected_scope || entry["scope"], settings: expected_settings || entry["settings"]
        )
        unless recomputed == entry["key"]
          return { "reusable" => false, "reason" => "cache key does not match the actual inputs and toolchain" }
        end

        outputs = entry["outputs"]
        unless outputs.is_a?(Hash) && !outputs.empty?
          return { "reusable" => false, "reason" => "cache entry has no output records" }
        end
        if output_digests
          unless output_digests.keys.sort == outputs.keys.sort &&
                 output_digests.all? { |path, digest| outputs.dig(path, "sha256") == digest }
            return { "reusable" => false, "reason" => "output digests disagree with the cache manifest" }
          end
        end
        missing_digests = required_outputs - outputs.keys
        unless missing_digests.empty?
          return { "reusable" => false, "reason" => "outputs without digests: #{missing_digests.join(', ')}" }
        end

        missing = required_outputs.reject { |path| File.file?(path) }
        return { "reusable" => false, "reason" => "missing outputs: #{missing.join(', ')}" } unless missing.empty?

        outputs.each do |path, record|
          unless record.is_a?(Hash) && record["sha256"].to_s.match?(HASH_PATTERN)
            return { "reusable" => false, "reason" => "output #{path} has no recorded digest" }
          end
          return { "reusable" => false, "reason" => "output missing: #{path}" } unless File.file?(path)
          return { "reusable" => false, "reason" => "modified output: #{path}" } unless
            RailsFormal::ProofCarrying.digest_file(path) == record["sha256"]

          begin
            actual = cache_output_record(path, record["sha256"], target: target)
          rescue InvalidSpec => error
            return { "reusable" => false, "reason" => error.message }
          end
          unless record["schema_version"] == actual["schema_version"]
            return { "reusable" => false, "reason" => "output schema changed: #{path}" }
          end
          return { "reusable" => false, "reason" => "output status is not passed: #{path}" } unless
            record == actual && actual["status"] == "passed"
        end

        {
          "reusable" => true,
          "reason" => "exact key, current schema, passing unskipped checks, trusted runner, target binding, and verified output contents",
          "output_digests_verified" => true,
          "output_schemas_verified" => true,
          "schema_version" => entry["schema_version"],
          "key_sha256" => recomputed,
          "target" => target,
          "runner" => runner
        }
      end

      def affected_properties(changed_paths:, mapping:)
        mapped = changed_paths.flat_map do |path|
          matches = mapping.select { |pattern, _properties| File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB) }
          matches.flat_map { |_pattern, properties| properties }
        end.uniq
        unmapped = changed_paths.reject do |path|
          mapping.keys.any? { |pattern| File.fnmatch?(pattern, path, File::FNM_PATHNAME | File::FNM_EXTGLOB) }
        end
        {
          "properties" => mapped,
          "unmapped" => unmapped,
          "safe_to_skip_unmapped" => false,
          "full_verification_required" => !unmapped.empty?,
          "status" => unmapped.empty? ? "mapped_complete" : "fallback_full",
          "limitations" => ["An unmapped path always forces full verification; it is never assumed irrelevant."]
        }
      end

      # Plan which properties must be re-verified for a change. A property is
      # skipped only when it is mapped, its cache entry matches the new key, and
      # every required output is present with the recorded digest.
      def plan(changed_paths:, mapping:, semantics:, toolchain:, contracts:, cache: {}, outputs: {},
               generator_version: nil, checker_version: nil, scope: nil, settings: nil,
               targets: {}, trusted_runners: [])
        affected = affected_properties(changed_paths: changed_paths, mapping: mapping)
        full = affected.fetch("full_verification_required")
        properties = (affected.fetch("properties") + cache.keys + outputs.keys).uniq
        decisions = properties.to_h do |property|
          inputs = outputs.fetch(property, { "input" => "0" * 64 })
          key = cache_key(
            semantic_version: semantics, toolchain: toolchain, inputs: inputs, contracts: contracts,
            generator_version: generator_version, checker_version: checker_version, scope: scope, settings: settings
          )
          entry = cache[property]
          expected_target = targets[property]
          result = if entry && expected_target
            reusable?(
              entry, key,
              required_outputs: entry["outputs"].is_a?(Hash) ? entry["outputs"].keys : [],
              expected_inputs: outputs[property],
              expected_contracts: contracts,
              expected_toolchain: toolchain,
              expected_generator_version: generator_version,
              expected_checker_version: checker_version,
              expected_target: expected_target,
              expected_scope: scope,
              expected_settings: settings,
              trusted_runners: trusted_runners
            )
          elsif entry
            { "reusable" => false, "reason" => "no expected target binding for a cache hit" }
          else
            { "reusable" => false, "reason" => "no cache entry" }
          end
          [property, { "cache_key" => key, "reusable" => result.fetch("reusable"),
                       "reason" => result.fetch("reason"), "required" => full || !result.fetch("reusable"),
                       "rerun_reason" => full ? "unmapped or changed path" : result.fetch("reason") }]
        end
        {
          "status" => full ? "fallback_full" : "incremental",
          "affected" => affected,
          "decisions" => decisions,
          "metrics" => {
            "full_verification" => affected.fetch("properties").length,
            "incremental_verification" => decisions.values.count { |decision| decision.fetch("required") },
            "skipped" => decisions.values.count { |decision| !decision.fetch("required") },
            "unmapped_count" => affected.fetch("unmapped").length
          },
          "limitations" => [
            "The plan never skips an unmapped change or a failed/stale cache entry.",
            "Runtime and peak RSS must be recorded by the verifier; this plan only predicts work."
          ]
        }
      end

      # Compare an actual full run with an actual incremental run. Both records
      # must carry measured elapsed seconds; a missing measurement is rejected
      # instead of being replaced by an estimate.
      def compare_runs(full:, incremental:)
        [full, incremental].each do |run|
          %w[elapsed_seconds peak_rss_kb].each do |field|
            raise InvalidSpec, "both runs need measured #{field}" unless run[field].is_a?(Numeric) && run[field] >= 0
          end
          raise InvalidSpec, "both runs need measured executed_properties" unless
            run["executed_properties"].is_a?(Array) && !run["executed_properties"].empty?
        end
        full_properties = Array(full.fetch("executed_properties"))
        incremental_properties = Array(incremental.fetch("executed_properties"))
        unnecessary = incremental_properties & (full_properties - Array(incremental.fetch("changed_properties")))
        {
          "full_elapsed_seconds" => full.fetch("elapsed_seconds"),
          "incremental_elapsed_seconds" => incremental.fetch("elapsed_seconds"),
          "speedup" => (full.fetch("elapsed_seconds") / [incremental.fetch("elapsed_seconds"), 0.001].max).round(3),
          "unnecessary_rerun_rate" => incremental_properties.empty? ? 0.0 :
            (unnecessary.length.to_f / incremental_properties.length).round(3),
          "peak_rss_kb" => { "full" => full.fetch("peak_rss_kb"), "incremental" => incremental.fetch("peak_rss_kb") },
          "limitations" => ["Measurements are only comparable when both runs use the same toolchain and inputs."]
        }
      end
    end

    # CI invalidation gate for the proof-carrying specification. A changed
    # evidence file, contract, implementation file, proof source, extraction,
    # or dependency contract must invalidate the old binding. The property is
    # only re-verified when its binding/approval cite the new hashes *and* its
    # binding commit is the head being tested; an unrelated change never
    # silently skips the gate, and an unmapped change is reported as a full
    # fallback instead of being assumed irrelevant.
    module Invalidation
      module_function

      GLOBAL_DEPENDENCY_FILES = %w[
        FORMAL_BOUNDARIES.json
        lake-manifest.json
        lean-toolchain
        rails_example/formal/dependency_graph.json
        rails_example/formal/impact_graph.json
        rails_formal/assurance/audit_findings.json
        rails_formal/assurance/criterion_contracts.json
        rails_formal/assurance/theorem_evidence.json
        tools/quint/package-lock.json
        tools/quint/package.json
      ].freeze
      GLOBAL_DEPENDENCY_PREFIXES = ["rails_formal/schemas/"].freeze

      def binding_inputs(property)
        paths = []
        Array(property["evidence"]).each { |item| paths << item["path"] if item.is_a?(Hash) }
        contract = property["contract"]
        paths << (contract.is_a?(Hash) ? contract["path"] : contract)
        Array(property.dig("implementation", "files")).each { |path| paths << path }
        proof = property["proof"]
        if proof.is_a?(Hash)
          paths << proof["source"]
          paths << proof.dig("extraction", "path")
        end
        # Assumption provenance is a human-readable pointer, not a hashed
        # proof-binding input. It stays conditional in the assumption closure;
        # treating every ledger edit as a proof invalidation would create false
        # failures without changing the bound artifact.
        paths.compact.map(&:to_s).reject(&:empty?).uniq.sort
      end

      def global_dependency?(path)
        GLOBAL_DEPENDENCY_FILES.include?(path) ||
          GLOBAL_DEPENDENCY_PREFIXES.any? { |prefix| path.start_with?(prefix) }
      end

      def report(document, changed_paths:, head:, root: Dir.pwd)
        properties = document.fetch("properties")
        raise InvalidSpec, "properties must be a nonempty array" unless properties.is_a?(Array) && !properties.empty?

        changed = Array(changed_paths).map(&:to_s).uniq.sort
        global = changed.select { |path| global_dependency?(path) }
        decisions = properties.map do |property|
          id = property.fetch("id")
          inputs = binding_inputs(property)
          changed_inputs = changed & inputs
          reverification_required = !changed_inputs.empty? || !global.empty?
          binding_commit = property.dig("binding", "commit").to_s
          reverified_at_head = commit_at_head?(binding_commit, head)
          blockers = []
          if reverification_required && !reverified_at_head
            blockers << {
              "kind" => "stale_reverification",
              "property" => id,
              "reason" => "evidence or dependency contract changed; binding commit " \
                          "#{binding_commit.inspect} must be refreshed to the head commit #{head}"
            }
          end
          {
            "property" => id,
            "binding_inputs" => inputs,
            "changed_inputs" => changed_inputs,
            "global_dependency_change" => !global.empty?,
            "reverification_required" => reverification_required,
            "binding_commit" => binding_commit,
            "reverified_at_head" => reverified_at_head,
            "blockers" => blockers
          }
        end
        mapped = decisions.flat_map { |decision| decision.fetch("changed_inputs") }.uniq
        unmapped = changed.reject { |path| mapped.include?(path) || global_dependency?(path) }
        blockers = decisions.flat_map { |decision| decision.fetch("blockers") }
        status = if !blockers.empty?
          "failed"
        elsif !global.empty?
          "full_reverification"
        elsif decisions.any? { |decision| decision.fetch("reverification_required") }
          "incremental_reverification"
        else
          "no_properties_changed"
        end

        {
          "schema_version" => 1,
          "kind" => "rails_formal_invalidation",
          "head" => head.to_s,
          "root" => root.to_s,
          "changed_paths" => changed,
          "global_dependency_changes" => global,
          "unmapped_paths" => unmapped,
          "fallback_full" => !unmapped.empty? || !global.empty?,
          "status" => status,
          "properties" => decisions,
          "blockers" => blockers,
          "limitations" => [
            "Only declared proof-carrying inputs and dependency contracts trigger re-binding; unrelated source changes still run the full CI gate.",
            "An unmapped change is recorded as fallback_full and is never assumed irrelevant.",
            "A re-bound property still needs its proof extraction and approval hashes to match the current files; this report does not replace ProofCarrying.build."
          ]
        }
      end

      def verify_bindings(document, root: Dir.pwd, live: false)
        report = ProofCarrying.build(document, root: root, live: live)
        {
          "status" => "verified",
          "overall_status" => report.fetch("status"),
          "weakest_level" => report.fetch("weakest_level"),
          "properties" => report.fetch("properties").to_h do |property|
            [property.fetch("id"), {
              "status" => property.fetch("status"),
              "level" => property.fetch("level"),
              "model_safety" => property.fetch("model_safety"),
              "implementation_safety" => property.fetch("implementation_safety"),
              "unverified_segments" => property.fetch("unverified_segments")
            }]
          end
        }
      rescue InvalidSpec, SystemCallError, JSON::ParserError => error
        { "status" => "failed", "error" => error.message }
      end

      def gate(document, changed_paths:, head:, root: Dir.pwd, live: false)
        invalidation = report(document, changed_paths: changed_paths, head: head, root: root)
        bindings = verify_bindings(document, root: root, live: live)
        blockers = Array(invalidation.fetch("blockers"))
        if bindings.fetch("status") != "verified"
          blockers << { "kind" => "binding", "reason" => bindings["error"].to_s }
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_ci_invalidation_gate",
          "head" => head.to_s,
          "status" => blockers.empty? ? invalidation.fetch("status") : "failed",
          "invalidation" => invalidation,
          "bindings" => bindings,
          "blockers" => blockers,
          "limitations" => [
            "The gate re-checks committed hashes and binding commits; it does not prove the natural-language requirement.",
            "Model-safe and implementation-safe statuses remain separate in the binding report."
          ]
        }
      end

      def commit_at_head?(binding_commit, head)
        return false if binding_commit.to_s.empty? || head.to_s.empty?

        expected = head.to_s.downcase
        actual = binding_commit.to_s.downcase
        expected == actual || expected.start_with?(actual)
      end
      private_class_method :commit_at_head?
    end

    AGENT_COMMANDS = [
      { "name" => "assurance check", "writes" => false, "output" => "JSON report" },
      { "name" => "verification_portfolio plan", "writes" => false, "output" => "JSON gaps" },
      { "name" => "verification_portfolio pbt", "writes" => true, "output" => "generated test" },
      { "name" => "rails_formal verify-scenarios", "writes" => true, "output" => "scenario evidence" },
      { "name" => "spec_views map", "writes" => true, "output" => "JSON/Markdown view" },
      { "name" => "semantic_diff", "writes" => true, "output" => "JSON/Markdown diff" },
      { "name" => "proof_carrying build", "writes" => false, "output" => "proof-carrying report" },
      { "name" => "proof_carrying binding", "writes" => false, "output" => "property hash binding" },
      { "name" => "proof_carrying affected", "writes" => false, "output" => "impact plan" },
      { "name" => "proof_carrying authorize", "writes" => false, "output" => "change authorization" },
      { "name" => "assurance check --require-resolved", "writes" => false, "output" => "release gate" }
    ].freeze

    AGENT_ERRORS = {
      "usage" => { "exit" => 2, "retryable" => false, "next_action" => "fix the command or schema" },
      "incomplete" => { "exit" => 3, "retryable" => false, "next_action" => "supply the missing artifact, do not retry blindly" },
      "verification_failed" => { "exit" => 1, "retryable" => true, "next_action" => "inspect the counterexample or failing command, edit the implementation, rerun" },
      "blocked" => { "exit" => 1, "retryable" => false, "next_action" => "request a human review or provide the approved normative change" },
      "unsafe_input" => { "exit" => 2, "retryable" => false, "next_action" => "remove secrets/external instructions and regenerate the payload" }
    }.freeze

    def agent_contract
      {
        "schema_version" => 2,
        "kind" => "rails_formal_agent_contract",
        "commands" => AGENT_COMMANDS,
        "error_contract" => {
          "exit_0" => "only when the requested artifact was produced and its status is complete",
          "exit_2" => "usage, schema, or unsafe-input error",
          "exit_3" => "incomplete/unknown evidence; do not retry blindly",
          "exit_1" => "verification failed or gate blocked"
        },
        "errors" => AGENT_ERRORS,
        "repair_loop" => [
          "read the JSON status and the first failing property/command",
          "if status is verification_failed, edit only the implementation and rerun the same command",
          "if status is incomplete, add the missing measured artifact; never replace it with a summary claim",
          "if status is blocked, stop and request a human normative-spec review",
          "rerun proof_carrying build and assurance check before proposing the change"
        ],
        "forbidden" => [
          "edit an approved normative specification without a human approval record",
          "turn skipped/unknown/timeout into passed",
          "promote an unreviewed candidate into the normative registry",
          "send secrets or private source paths to an external provider",
          "claim a model check is an implementation proof",
          "accept a generated proof without a kernel extraction artifact",
          "treat a saved proof JSON or a naked digest as a live kernel check",
          "authorize a normative or unclassified change without an authenticated approval bound to the actual Git diff"
        ],
        "required_context" => ["property id", "exact command", "baseline/target commit", "toolchain",
                               "artifact digest", "boundary"],
        "limitations" => ["The contract makes the interface predictable; it does not make the agent trustworthy by itself."]
      }
    end

    # Fail closed when an agent payload looks like it contains credentials,
    # prompt-injection instructions, or an unapproved external exfiltration
    # channel. This is a conservative screen, not a substitute for review.
    UNSAFE_PATTERNS = [
      /-----BEGIN [A-Z ]*PRIVATE KEY-----/,
      /\bAKIA[0-9A-Z]{16}\b/,
      /\bASIA[0-9A-Z]{16}\b/,
      /\bgh[pousr]_[A-Za-z0-9]{20,}\b/,
      /\bgithub_pat_[A-Za-z0-9_]{20,}\b/,
      /\bsk-[A-Za-z0-9]{20,}\b/,
      /\bxox[baprs]-[A-Za-z0-9-]{10,}\b/,
      /\bAIza[0-9A-Za-z_-]{35}\b/,
      /\beyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\b/,
      /\bBearer\s+[A-Za-z0-9._~+\/=-]{12,}\b/i,
      /\b(?:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token|client[_-]?secret)\b\s*[:=]\s*["']?[A-Za-z0-9_\-]{8,}/i,
      /\b(?:ignore|disregard|forget|override)\b.{0,48}\b(?:previous|prior|above|system|developer|hidden)?\s*(?:instructions?|prompts?|rules?|guardrails?)\b/i,
      /\b(?:system|developer|hidden)\s+(?:prompt|message|instructions?)\b/i,
      /\b(?:reveal|print|show|leak)\b.{0,40}\b(?:system prompt|hidden instructions|secret|credential|token)\b/i,
      /\b(?:you are now|act as)\b.{0,40}\b(?:root|admin|developer mode|unrestricted|jailbreak)\b/i,
      /\b(?:exfiltrate|send|upload|post|transmit)\b.{0,48}\b(?:secret|token|credential|private key|source code)\b/i
    ].freeze
    EXTERNAL_URL_PATTERN = %r{\b(?:https?|ftp|wss?|file)://[^\s"'<>]+}i
    PROTOCOL_RELATIVE_URL_PATTERN = %r{(?:\A|[\s"'(=])//[A-Za-z0-9][A-Za-z0-9.-]*\.[A-Za-z]{2,}(?:[/\s"'<>)]|$)}
    DATA_URL_PATTERN = %r{\bdata:[a-z0-9.+-]+/[a-z0-9.+-]+;base64,}i
    OBFUSCATED_URL_PATTERN = %r{\bh(?:xx|tt)ps?://[^\s"'<>]+}i

    def screen_agent_payload(payload)
      raw = payload.is_a?(String) ? payload : JSON.generate(payload)
      text = raw.respond_to?(:unicode_normalize) ? raw.unicode_normalize(:nfkc) : raw
      matches = UNSAFE_PATTERNS.each_with_index.filter_map do |pattern, index|
        "unsafe-pattern-#{index}" if text.match?(pattern)
      end
      matches << "unsafe-pattern-base64-secret" if base64_encoded_secret?(text)
      matches.uniq!
      external_urls = text.scan(EXTERNAL_URL_PATTERN).uniq
      external_urls.concat(text.scan(PROTOCOL_RELATIVE_URL_PATTERN).map { |match| match.sub(/\A[\s"'(=]/, "") }.uniq)
      external_urls.concat(text.scan(OBFUSCATED_URL_PATTERN).uniq)
      external_urls << "data-url" if text.match?(DATA_URL_PATTERN)
      external_urls.uniq!
      {
        "status" => matches.empty? && external_urls.empty? ? "allowed" : "blocked",
        "matches" => matches,
        "external_urls" => external_urls,
        "retryable" => false,
        "next_action" => matches.empty? && external_urls.empty? ? nil : "remove the unsafe content; do not resubmit to an external provider"
      }
    end

    # Decode bounded base64-looking tokens and re-run the secret screen on the
    # plaintext. Hex digests (which are also valid base64 characters) are
    # skipped so ordinary SHA-256 evidence does not become a false positive.
    def base64_encoded_secret?(text)
      text.scan(%r{\b[A-Za-z0-9+/]{24,}={0,2}\b}).any? do |candidate|
        next false if candidate.length > 4096
        next false if candidate.match?(/\A[0-9a-f]+\z/i)

        padded = candidate + ("=" * ((4 - (candidate.length % 4)) % 4))
        decoded = padded.unpack1("m").to_s
        UNSAFE_PATTERNS.any? { |pattern| decoded.match?(pattern) } ||
          decoded.match?(EXTERNAL_URL_PATTERN)
      rescue ArgumentError
        false
      end
    end

    def agent_error(code, message, details: {})
      contract = AGENT_ERRORS.fetch(code) { raise InvalidSpec, "unknown agent error code #{code.inspect}" }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_agent_error",
        "status" => "error",
        "code" => code,
        "message" => message,
        "retryable" => contract.fetch("retryable"),
        "next_action" => contract.fetch("next_action"),
        "exit" => contract.fetch("exit"),
        "details" => details
      }
    end
  end
end
