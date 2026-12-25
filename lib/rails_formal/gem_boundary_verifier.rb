# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"

module RailsFormal
  # Phase 3 (#191, #194): Real Gem & Native Extension Boundary Verifier.
  #
  # Observes real CRuby execution of gems/C-extensions (`json`, `bigdecimal`,
  # `sqlite3`, etc.), records loaded binary paths and SHA-256 digests, runs
  # differential contract checks (inputs, outputs, exceptions, side effects),
  # and tracks four strictly separated assurance states:
  #   - `executable`  (real gem loaded & executed in CRuby)
  #   - `specified`   (input/output/exception/side-effect contract defined)
  #   - `formalized`  (formal model/summary attached)
  #   - `proved`      (machine-checked proof of implementation; NEVER implied by binary hash match alone)
  module GemBoundaryVerifier
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gem_boundary_verification"

    module_function

    def verify_builtin_boundaries(repo_root:)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")
      use_bundle = File.file?(File.join(rails_dir, "Gemfile"))

      probe_script = <<~'RUBY'
        require "digest"
        require "json"
        require "bigdecimal"

        def loaded_native_for(pattern)
          $LOADED_FEATURES.select { |p| p.match?(pattern) && p.match?(/\.(so|dll|bundle|dylib)\z/i) && File.file?(p) }.uniq.map do |p|
            { "path" => p, "sha256" => Digest::SHA256.hexdigest(File.binread(p)), "bytes" => File.size(p) }
          end
        end

        results = []

        # 1. json (C extension)
        json_checks = []
        json_checks << { "case" => "parse_roundtrip", "passed" => (JSON.parse('{"a":1,"b":[true,null]}') == { "a" => 1, "b" => [true, nil] }) }
        json_err = begin; JSON.parse("{bad"); nil; rescue JSON::ParserError => e; e.class.name; end
        json_checks << { "case" => "invalid_json_raises_parser_error", "passed" => (json_err == "JSON::ParserError") }
        results << {
          "gem_name" => "json",
          "version" => JSON::VERSION,
          "classification" => "ruby_plus_c",
          "loaded_binaries" => loaded_native_for(%r{json/ext}i),
          "contract_checks" => json_checks,
          "states" => {
            "executable" => true,
            "specified" => true,
            "formalized" => false,
            "proved" => false
          },
          "proof_boundary_note" => "Binary SHA-256 identity and differential checks do NOT constitute a formal proof of the C implementation."
        }

        # 2. bigdecimal (C extension)
        bd_checks = []
        bd_checks << { "case" => "exact_decimal_addition", "passed" => ((BigDecimal("0.1") + BigDecimal("0.2")) == BigDecimal("0.3")) }
        bd_err = begin; BigDecimal("not_a_number"); nil; rescue ArgumentError => e; e.class.name; end
        bd_checks << { "case" => "invalid_decimal_raises_argument_error", "passed" => (bd_err == "ArgumentError") }
        results << {
          "gem_name" => "bigdecimal",
          "version" => (defined?(BigDecimal::VERSION) ? BigDecimal::VERSION : "stdlib"),
          "classification" => "ruby_plus_c",
          "loaded_binaries" => loaded_native_for(/bigdecimal/i),
          "contract_checks" => bd_checks,
          "states" => {
            "executable" => true,
            "specified" => true,
            "formalized" => false,
            "proved" => false
          },
          "proof_boundary_note" => "Binary SHA-256 identity and differential checks do NOT constitute a formal proof of the C implementation."
        }

        # 3. sqlite3 (C extension via rails_example bundle when available)
        begin
          require "sqlite3"
          db = SQLite3::Database.new(":memory:")
          db.execute("CREATE TABLE t (k TEXT UNIQUE, v INTEGER)")
          db.execute("INSERT INTO t VALUES ('a', 1)")
          sq_err = begin; db.execute("INSERT INTO t VALUES ('a', 2)"); nil; rescue SQLite3::ConstraintException => e; e.class.name; end
          db.transaction do
            db.execute("INSERT INTO t VALUES ('b', 2)")
            raise "abort_tx"
          end rescue nil
          rows = db.execute("SELECT k, v FROM t ORDER BY k")
          sq_checks = [
            { "case" => "unique_constraint_raises", "passed" => (sq_err == "SQLite3::ConstraintException") },
            { "case" => "transaction_rollback_side_effect", "passed" => (rows == [["a", 1]]) }
          ]
          results << {
            "gem_name" => "sqlite3",
            "version" => SQLite3::VERSION,
            "sqlite_library_version" => SQLite3::SQLITE_VERSION,
            "classification" => "ruby_plus_c",
            "loaded_binaries" => loaded_native_for(/sqlite3/i),
            "contract_checks" => sq_checks,
            "states" => {
              "executable" => true,
              "specified" => true,
              "formalized" => false,
              "proved" => false
            },
            "proof_boundary_note" => "Binary SHA-256 identity and differential checks do NOT constitute a formal proof of SQLite C library internals."
          }
        rescue LoadError => e
          results << {
            "gem_name" => "sqlite3",
            "classification" => "ruby_plus_c",
            "error" => e.message,
            "states" => { "executable" => false, "specified" => true, "formalized" => false, "proved" => false }
          }
        end

        puts "GEM_PROBE_JSON=" + JSON.generate({
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "gems" => results
        })
      RUBY

      env = use_bundle ? { "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile") } : {}
      cmd = use_bundle ? [ruby34, "-rbundler/setup", "-e", probe_script] : [ruby34, "-e", probe_script]
      opts = use_bundle ? { chdir: rails_dir } : {}

      out, err, st = Open3.capture3(env, *cmd, **opts)
      line = out.lines.find { |l| l.start_with?("GEM_PROBE_JSON=") }
      raise "Gem boundary probe failed (exit=#{st.exitstatus}): #{err}" unless st.success? && line

      payload = JSON.parse(line.sub("GEM_PROBE_JSON=", ""))
      all_checks_passed = payload.fetch("gems").all? do |g|
        g.dig("states", "executable") == true &&
          Array(g["contract_checks"]).all? { |c| c["passed"] == true }
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "executed_at" => Time.now.utc.iso8601,
        "ruby_version" => payload["ruby_version"],
        "ruby_platform" => payload["ruby_platform"],
        "all_executable_and_contract_checks_passed" => all_checks_passed,
        "any_claimed_proved_from_hash_only" => payload.fetch("gems").any? { |g| g.dig("states", "proved") == true },
        "gems" => payload["gems"]
      }
    end
  end
end
