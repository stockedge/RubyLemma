# frozen_string_literal: true

require "json"
require "digest"
require "open3"

module RailsFormal
  module CrubyDivisionTrace
    TAG = "v4.0.10"
    COMMIT = "a704b7cd95a42cc0cf5f307137bf3aac0285b915"
    RUNTIME_REVISION = "a704b7cd95a42cc0cf5f307137bf3aac0285b915"
    FILES = {
      "insns.def" => ["f9bc7354b0a117e6f78827d271ee865d22796eef6205509282d4fd50117d5bb1",
                      "opt_div instruction calls vm_opt_div and falls back to CALL_SIMPLE_METHOD when it returns Qundef", "1362-1378"],
      "vm_insnhelper.c" => ["e80c2baded277eda9c00bb81d90b2a719d50c74b369af3489ae1b26ac89d7cd3",
                            "vm_opt_div checks fixnum operands and the redefinition guard, calls rb_fix_div_fix, and returns Qundef for zero divisor", "6826-6843"],
      "internal/fixnum.h" => ["d68f1977f717810fbfd67b1524b9c29ecbe09862951579d060f4e0a89199a983",
                              "rb_fix_div_fix delegates to rb_fix_divmod_fix and returns the quotient", "150-157"],
      "numeric.c" => ["b23b49ed78fa7549d20043bc80b2c76632ba0a75d514fb2b64c5eeb4640aed4b",
                      "fallback Integer division checks zero via rb_num_zerodiv; rb_int_div is bound to Integer /", "208-212, 4371-4395, 4426-4434, 6522"]
    }.freeze
    TRACE = [
      "Ruby source `-3 / 2` disassembles to opt_div on CRuby 4.0.10",
      "opt_div invokes vm_opt_div; fixnum operands with the original / method use rb_fix_div_fix",
      "zero divisor returns Qundef from vm_opt_div and reaches the ordinary Integer / method, which raises ZeroDivisionError"
    ].freeze
    EXPECTED = {
      "-3 / 2" => -2,
      "3 / -2" => -2,
      "-3 / -2" => 1,
      "1 / 0" => "ZeroDivisionError"
    }.freeze

    module_function

    def validate_manifest(document)
      errors = []
      errors << "schema is not pinned" unless document["schema"] == "cruby-integer-division-source-trace/v1"
      source = document["source"]
      errors << "source tag is not pinned" unless source.is_a?(Hash) && source["tag"] == TAG
      errors << "source commit is not pinned" unless source.is_a?(Hash) && source["commit"] == COMMIT
      errors << "source repository is not pinned" unless source.is_a?(Hash) && source["repository"] == "https://github.com/ruby/ruby"
      archive = source.is_a?(Hash) ? source["official_release_archive"] : nil
      unless archive.is_a?(Hash) && archive["url"] == "https://cache.ruby-lang.org/pub/ruby/4.0/ruby-4.0.10.tar.gz" &&
             archive["sha256"] == "b53eef3371fa5d3e3b74340edcd015f06d5d8853968d4e539a5264fce41ed9f1"
        errors << "official release archive digest is not pinned"
      end
      files = source.is_a?(Hash) ? source["files"] : nil
      unless files.is_a?(Array) && files.length == FILES.length
        errors << "source file inventory is incomplete"
      else
        observed = files.to_h { |entry| [entry["path"], [entry["sha256"], entry["role"], entry["lines"]]] }
        errors << "source file entries differ from the pinned inventory" unless observed == FILES
      end
      errors << "source-to-C trace mapping differs from the pinned path" unless document["trace"] == TRACE
      observations = document["native_observations"]
      actual = if observations.is_a?(Array)
                 observations.to_h do |entry|
                   value = entry["exception"] || entry["value"]
                   [entry["expression"], value]
                 end
               end
      errors << "native observations differ from the pinned examples" unless actual == EXPECTED
      scope = document["scope"]
      errors << "scope claims a reproducible build" unless scope.is_a?(Hash) &&
        scope.dig("not_established").include?("a reproducible CRuby build or its compiler flags")
      errors << "upstream source must not be vendored" unless scope.is_a?(Hash) && scope["vendored_upstream_source"] == false
      errors
    rescue NoMethodError, TypeError
      ["malformed source trace inventory"]
    end

    def probe(ruby_bin)
      script = <<~'RUBY'
        require "json"
        raise "wrong CRuby version" unless RUBY_VERSION == "4.0.10"
        raise "wrong CRuby revision" unless RUBY_REVISION == "a704b7cd95a42cc0cf5f307137bf3aac0285b915"
        expressions = ["-3 / 2", "3 / -2", "-3 / -2", "1 / 0"]
        observations = expressions.map do |expression|
          begin
            { "expression" => expression, "value" => eval(expression, TOPLEVEL_BINDING, "<division-trace>") }
          rescue Exception => error
            { "expression" => expression, "exception" => error.class.name }
          end
        end
        puts JSON.generate(
          "ruby_version" => RUBY_VERSION,
          "ruby_revision" => RUBY_REVISION,
          "platform" => RUBY_PLATFORM,
          "opcode_present" => RubyVM::InstructionSequence.compile("x = -3 / 2").disasm.match?(/\bopt_div\b/),
          "observations" => observations
        )
      RUBY
      stdout, stderr, status = Open3.capture3(ruby_bin, "-e", script)
      raise "CRuby probe failed (#{status.exitstatus}): #{stderr.strip}" unless status.success?

      JSON.parse(stdout)
    end

    # Rehashes the four files in an already extracted official source tree.
    # It does not fetch or trust any sidecar digest from that tree.
    def validate_source_tree(root)
      return ["source tree root is not a directory"] unless root && File.directory?(root)

      errors = []
      FILES.each do |relative, (expected_hash, _role, _lines)|
        path = File.join(root, relative)
        if File.symlink?(path)
          errors << "#{relative} must be a regular file, not a symlink"
        elsif !File.file?(path)
          errors << "#{relative} is missing from the source tree"
        elsif Digest::SHA256.file(path).hexdigest != expected_hash
          errors << "#{relative} SHA256 differs from the pinned source"
        end
      end
      errors
    end

    def validate_observation(observation)
      return false unless observation.is_a?(Hash) && observation["ruby_version"] == "4.0.10" &&
                          observation["ruby_revision"] == RUNTIME_REVISION
      return false unless observation["opcode_present"] == true

      rows = observation["observations"]
      return false unless rows.is_a?(Array)

      actual = rows.to_h { |entry| [entry["expression"], entry["exception"] || entry["value"]] }
      actual == EXPECTED
    rescue NoMethodError, TypeError
      false
    end
  end
end
