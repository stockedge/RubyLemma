# frozen_string_literal: true

require "open3"
require "rbconfig"
require "tmpdir"
require "digest"
require "json"
require_relative "ruby_integer_model"

module RailsFormal
  module GeneratedRuleReplay
    ROOT = File.expand_path("../..", __dir__)
    APPROVED_LEAN_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    OPTION_INT_LIST_FAMILIES = %w[
      exclude_odd_even exclude_positive_negative exclude_even_zero exclude_odd_zero exclude_positive_zero
      exclude_negative_zero exclude_odd_positive exclude_odd_negative exclude_even_positive exclude_even_negative
      include_positive_negative include_odd_zero include_positive_zero include_negative_zero
      include_positive_negative_zero include_odd_even_zero include_odd_positive_zero include_odd_negative_zero
      include_even_positive_zero include_even_negative_zero include_odd_even_positive include_odd_even_negative
      include_odd_positive_negative include_even_positive_negative
    ].freeze
    OPTION_INT_LIST_OUTPUT_PROBES = [[], [nil], [0], [1], [-1], [0, 0], [1, 2], [2, 1], [nil, 0], [nil, nil], [1, 0], [-1, 1]].freeze
    OPTION_INT_LIST_DIFFERENTIAL_SEED = 0x5EED95
    OPTION_INT_LIST_RANDOM_PROBES_PER_INPUT = 64
    RUNNER = <<~'RUBY_SOURCE'
      require "json"
      file, klass, method, output = ARGV
      inputs = JSON.parse(STDIN.read)
      require file
      option_encoding = ENV["LEAN_RUBY_OPTION_ENCODING"]
      needles = ENV["LEAN_RUBY_NEEDLES"] ? JSON.parse(ENV["LEAN_RUBY_NEEDLES"]) : nil
      if option_encoding
        inputs = inputs.each_with_index.map do |args, index|
          value = args.last
          encoded = case option_encoding
                    when "int_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      value.map { |item| item.nil? ? nil : LeanRuntime::Option::Some.new(value: item) }
                    when "bool_scalar"
                      value.nil? ? nil : LeanRuntime::Option::Some.new(value: value)
                    when "unit_scalar"
                      value.nil? ? nil : LeanRuntime::Option::Some.new(value: nil)
                    when "observed_empty"
                      if value.is_a?(Array) || value.is_a?(String) || value.is_a?(Hash)
                        value.empty? ? Recovered::Observed::Empty.new : Recovered::Observed::Nonempty.new
                      else
                        Recovered::Observed::Other.new
                      end
                    when "observed_frozen"
                      value == true ? Recovered::Observed::Frozen.new : Recovered::Observed::Unfrozen.new
                    when "observed_exist"
                      value == true ? Recovered::Observed::Present.new : Recovered::Observed::Absent.new
                    when "observed_truthy"
                      case value
                      when nil then Recovered::Observed::Nil.new
                      when false then Recovered::Observed::Fls.new
                      else Recovered::Observed::Truthy.new
                      end
                    when "int_range"
                      unless value.is_a?(Hash) && value["type"] == "range" && value["begin"].is_a?(Integer) &&
                             value["end"].is_a?(Integer) && [true, false].include?(value["exclusive"])
                        raise ArgumentError, "final checker argument must be an integer range record"
                      end

                      LeanRuntime::Prod.new(value.fetch("begin"),
                                            LeanRuntime::Prod.new(value.fetch("end"), value.fetch("exclusive")))
                    when "attributes"
                      raise ArgumentError, "final checker argument must be attribute pairs" unless value.is_a?(Array)

                      value.map do |pair|
                        unless pair.is_a?(Array) && pair.size == 2 && pair[0].is_a?(String) && pair[1].is_a?(Integer)
                          raise ArgumentError, "attribute probe must contain a String and Integer"
                        end

                        LeanRuntime::Prod.new(pair[0], pair[1])
                      end
                    when "literal_falsey_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      value.map do |item|
                        case item
                        when nil then Recovered::LiteralOrFalsey::FalseyNil.new
                        when false then Recovered::LiteralOrFalsey::FalseyFalse.new
                        when Integer then Recovered::LiteralOrFalsey::Int.new(item)
                        else raise ArgumentError, "unsupported LiteralOrFalsey replay member"
                        end
                      end
                    when "literal_true_nil_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      value.map do |item|
                        case item
                        when nil then Recovered::LiteralOrTrueNil::Nilv.new
                        when false then Recovered::LiteralOrTrueNil::Fls.new
                        when true then Recovered::LiteralOrTrueNil::Tru.new
                        when Integer then Recovered::LiteralOrTrueNil::Int.new(item)
                        else raise ArgumentError, "unsupported LiteralOrTrueNil replay member"
                        end
                      end
                    when "literal_truthy_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      value.map do |item|
                        case item
                        when nil then Recovered::LiteralOrTruthy::Nilv.new
                        when false then Recovered::LiteralOrTruthy::Fls.new
                        when Integer then Recovered::LiteralOrTruthy::Int.new(item)
                        else Recovered::LiteralOrTruthy::Tru.new
                        end
                      end
                    when "true_or_truthy_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      value.map do |item|
                        case item
                        when nil then Recovered::TrueOrTruthy::Nilv.new
                        when false then Recovered::TrueOrTruthy::Fls.new
                        when true then Recovered::TrueOrTruthy::Tru.new
                        when Integer then Recovered::TrueOrTruthy::Int.new(item)
                        when String then Recovered::TrueOrTruthy::Str.new
                        else Recovered::TrueOrTruthy::Str.new
                        end
                      end
                    when "needle_member_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      needle = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "needle member replay requires a String needle" unless needle.is_a?(String)

                      value.map do |item|
                        item == needle ? Recovered::NeedleMember::Hit.new : Recovered::NeedleMember::Miss.new
                      end
                    when "needle_index_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      probe_needles = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "needle index replay requires String or tagged Symbol needles" unless probe_needles.is_a?(Array) && probe_needles.all? { |needle| needle.is_a?(String) || (needle.is_a?(Hash) && needle["type"] == "symbol" && needle["name"].is_a?(String)) }

                      value.map do |item|
                        hit = probe_needles.index(item)
                        hit.nil? ? Recovered::NeedleIndex::Miss.new : Recovered.const_get(:NeedleIndex).const_get("Hit#{hit}").new
                      end
                    when "int_or_str_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires Integer and String" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0].is_a?(Integer) && mixed[1].is_a?(String)

                      value.map do |item|
                        if item == mixed[0]
                          Recovered::IntOrStrMember::IntLit.new
                        elsif item == mixed[1]
                          Recovered::IntOrStrMember::StrLit.new
                        else
                          Recovered::IntOrStrMember::Other.new
                        end
                      end
                    when "int_or_sym_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires Integer and tagged Symbol" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0].is_a?(Integer) && mixed[1].is_a?(Hash) && mixed[1]["type"] == "symbol" && mixed[1]["name"].is_a?(String)

                      value.map do |item|
                        if item == mixed[0]
                          Recovered::IntOrSymMember::IntLit.new
                        elsif item == mixed[1]
                          Recovered::IntOrSymMember::SymLit.new
                        else
                          Recovered::IntOrSymMember::Other.new
                        end
                      end
                    when "str_or_sym_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires String and tagged Symbol" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0].is_a?(String) && mixed[1].is_a?(Hash) && mixed[1]["type"] == "symbol" && mixed[1]["name"].is_a?(String)

                      value.map do |item|
                        if item == mixed[0]
                          Recovered::StrOrSymMember::StrLit.new
                        elsif item == mixed[1]
                          Recovered::StrOrSymMember::SymLit.new
                        else
                          Recovered::StrOrSymMember::Other.new
                        end
                      end
                    when "true_or_str_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires true and String" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0] == true && mixed[1].is_a?(String)

                      value.map do |item|
                        if item == true
                          Recovered::TrueOrStrMember::TrueLit.new
                        elsif item == mixed[1]
                          Recovered::TrueOrStrMember::StrLit.new
                        else
                          Recovered::TrueOrStrMember::Other.new
                        end
                      end
                    when "false_or_str_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires false and String" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0] == false && mixed[1].is_a?(String)

                      value.map do |item|
                        if item == false
                          Recovered::FalseOrStrMember::FalseLit.new
                        elsif item == mixed[1]
                          Recovered::FalseOrStrMember::StrLit.new
                        else
                          Recovered::FalseOrStrMember::Other.new
                        end
                      end
                    when "nil_or_str_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires nil and String" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0].nil? && mixed[1].is_a?(String)

                      value.map do |item|
                        if item.nil?
                          Recovered::NilOrStrMember::NilLit.new
                        elsif item == mixed[1]
                          Recovered::NilOrStrMember::StrLit.new
                        else
                          Recovered::NilOrStrMember::Other.new
                        end
                      end
                    when "true_or_sym_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires true and tagged Symbol" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0] == true && mixed[1].is_a?(Hash) && mixed[1]["type"] == "symbol" && mixed[1]["name"].is_a?(String)

                      value.map do |item|
                        if item == true
                          Recovered::TrueOrSymMember::TrueLit.new
                        elsif item == mixed[1]
                          Recovered::TrueOrSymMember::SymLit.new
                        else
                          Recovered::TrueOrSymMember::Other.new
                        end
                      end
                    when "false_or_sym_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires false and tagged Symbol" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0] == false && mixed[1].is_a?(Hash) && mixed[1]["type"] == "symbol" && mixed[1]["name"].is_a?(String)

                      value.map do |item|
                        if item == false
                          Recovered::FalseOrSymMember::FalseLit.new
                        elsif item == mixed[1]
                          Recovered::FalseOrSymMember::SymLit.new
                        else
                          Recovered::FalseOrSymMember::Other.new
                        end
                      end
                    when "nil_or_sym_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      mixed = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "mixed member replay requires nil and tagged Symbol" unless mixed.is_a?(Array) && mixed.size == 2 && mixed[0].nil? && mixed[1].is_a?(Hash) && mixed[1]["type"] == "symbol" && mixed[1]["name"].is_a?(String)

                      value.map do |item|
                        if item.nil?
                          Recovered::NilOrSymMember::NilLit.new
                        elsif item == mixed[1]
                          Recovered::NilOrSymMember::SymLit.new
                        else
                          Recovered::NilOrSymMember::Other.new
                        end
                      end
                    when "symbol_member_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      needle = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "symbol member replay requires a tagged Symbol needle" unless needle.is_a?(Hash) && needle["type"] == "symbol" && needle["name"].is_a?(String)

                      value.map do |item|
                        item == needle ? Recovered::SymbolMember::Hit.new : Recovered::SymbolMember::Miss.new
                      end
                    when "true_member_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      needle = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "true member replay requires the true needle" unless needle == true

                      value.map do |item|
                        item == true ? Recovered::TrueMember::Hit.new : Recovered::TrueMember::Miss.new
                      end
                    when "false_member_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      needle = needles.is_a?(Array) ? needles[index] : nil
                      raise ArgumentError, "false member replay requires the false needle" unless needle == false

                      value.map do |item|
                        item == false ? Recovered::FalseMember::Hit.new : Recovered::FalseMember::Miss.new
                      end
                    when "nil_literal_member_list"
                      raise ArgumentError, "final checker argument must be an array" unless value.is_a?(Array)

                      raise ArgumentError, "nil literal member replay requires the nil needle" unless needles.is_a?(Array) && needles[index].nil?

                      value.map do |item|
                        item.nil? ? Recovered::NilLiteralMember::Hit.new : Recovered::NilLiteralMember::Miss.new
                      end
                    else
                      raise ArgumentError, "unknown Option replay encoding"
                    end
          args[0...-1] + [encoded]
        end
      end
      target = Object.const_get(klass)
      values = inputs.map do |args|
        value = target.public_send(method, *args)
        serializable = lambda do |item|
          case item
          when Integer, TrueClass, FalseClass, String, NilClass then item
          when Symbol then { "type" => "symbol", "name" => item.to_s }
          when Array then item.map { |child| serializable.call(child) }
          when Hash
            entries = []
            item.each do |key, child|
              return { "unsupported_type" => item.class.name } unless key.is_a?(String) || key.is_a?(Symbol)

              encoded_key = key.is_a?(Symbol) ? { "type" => "symbol", "name" => key.to_s } : key
              entries << { "key" => encoded_key, "value" => serializable.call(child) }
            end
            { "type" => "hash", "entries" => entries }
          when Range
            return { "unsupported_type" => item.class.name } unless item.begin.is_a?(Integer) && item.end.is_a?(Integer)

            { "type" => "range", "begin" => item.begin, "end" => item.end, "exclusive" => item.exclude_end? }
          else { "unsupported_type" => item.class.name }
          end
        end
        serializable.call(value)
      rescue StandardError => e
        { "exception" => e.class.name }
      end
      File.write(output, JSON.generate(values))
    RUBY_SOURCE

    module_function

    def run(artifact, opts, family)
      report = { "kind" => "#{artifact&.dig('domain') || 'rule'}_runtime_comparison", "impl_correspondence_verified" => false,
                 "seed" => opts[:seed], "checked_inputs" => 0 }
      return report.merge("status" => "unsupported") unless artifact && artifact["status"] == "candidates_generated"
      constraint_mode = %w[bounds parity include prefix exclude_prefix hash_keys substring exclude_substring include_odd include_even include_odd_even include_positive_negative include_false_nil include_false_nil_literals include_true_nil include_true_nil_literals include_true_false include_true_falsey include_nil_truthy include_false_truthy include_truthy_falsey include_be_nil_truthy include_literal_nil include_literal_falsey include_literal_nil_literals include_literal_false_literals include_literal_true_literals include_literal_string include_literal_strings include_literal_int_string include_literal_symbol include_literal_symbols include_literal_int_symbol include_literal_str_symbol include_literal_true_string include_literal_false_string include_literal_nil_string include_literal_true_symbol include_literal_false_symbol include_literal_nil_symbol include_literal_true include_literal_false include_nil_literal include_odd_zero include_positive_zero include_negative_zero include_positive_negative_zero include_odd_even_zero include_odd_positive_zero include_odd_negative_zero include_even_positive_zero include_even_negative_zero include_odd_even_positive include_odd_even_negative include_odd_positive_negative include_even_positive_negative contain_odd_even contain_odd_positive contain_odd_odd contain_even_even contain_positive_negative contain_positive_positive contain_negative_negative contain_zero_zero contain_positive_zero contain_negative_zero contain_odd_zero contain_even_zero contain_literal_even contain_literal_zero contain_literal_odd contain_literal_positive contain_literal_negative contain_literal_nil contain_nil_be_nil contain_be_nil_be_nil contain_literal_falsey contain_false_falsey contain_false_nil contain_true_nil contain_true_falsey contain_true_truthy contain_nil_truthy contain_false_truthy contain_truthy_falsey contain_truthy_truthy contain_be_nil_truthy contain_nil_falsey contain_be_nil_falsey contain_falsey_falsey contain_literal_truthy nil non_nil truthy empty frozen exist instance_of kind_of cover respond_to have_attributes falsey include_positive include_negative include_zero all_odd all_even all_positive all_negative all_zero exclude_negative exclude_positive exclude_even exclude_zero exclude_odd exclude_odd_even exclude_positive_negative exclude_even_zero exclude_odd_zero exclude_positive_zero exclude_negative_zero exclude_odd_positive exclude_odd_negative exclude_even_positive exclude_even_negative exclude].include?(artifact["domain"])
      return report.merge("status" => "blocked_underspecified") unless constraint_mode || artifact["candidates"].one?

      raise ArgumentError, "provide an implementation with --impl-file" unless opts[:impl_file] && File.file?(opts[:impl_file])
      raise ArgumentError, "--trials must be positive" unless opts[:trials].positive?

      path = File.realpath(opts[:impl_file])
      klass = opts[:impl_class] || artifact.dig("target", "class")
      method = opts[:impl_method] || artifact.dig("target", "method")
      raise ArgumentError, "provide --impl-class and --impl-method" unless klass && method

      report.merge!("source_sha256" => Digest::SHA256.file(path).hexdigest, "class" => klass, "method" => method)
      if %w[lookup collection].include?(artifact["domain"])
        return compare_lookup(artifact, family, path, klass, method, report)
      end
      if constraint_mode
        report["comparison_mode"] = { "parity" => "integer_parity", "include" => "array_include", "prefix" => "string_prefix", "exclude_prefix" => "string_exclude_prefix", "hash_keys" => "hash_keys", "substring" => "string_substring", "exclude_substring" => "string_exclude_substring", "include_odd" => "array_include_odd", "include_even" => "array_include_even", "include_odd_even" => "array_include_odd_even", "include_positive_negative" => "array_include_positive_negative", "include_false_nil" => "array_include_false_nil", "include_false_nil_literals" => "array_include_false_nil_literals", "include_true_nil" => "array_include_true_nil", "include_true_nil_literals" => "array_include_true_nil_literals", "include_true_false" => "array_include_true_false", "include_true_falsey" => "array_include_true_falsey", "include_nil_truthy" => "array_include_nil_truthy", "include_false_truthy" => "array_include_false_truthy", "include_truthy_falsey" => "array_include_truthy_falsey", "include_be_nil_truthy" => "array_include_be_nil_truthy", "include_literal_nil" => "array_include_literal_nil", "include_literal_falsey" => "array_include_literal_falsey", "include_literal_nil_literals" => "array_include_literal_nil_literals", "include_literal_false_literals" => "array_include_literal_false_literals", "include_literal_true_literals" => "array_include_literal_true_literals", "include_literal_string" => "array_include_literal_string", "include_literal_strings" => "array_include_literal_strings", "include_literal_int_string" => "array_include_literal_int_string", "include_literal_symbol" => "array_include_literal_symbol", "include_literal_symbols" => "array_include_literal_symbols", "include_literal_int_symbol" => "array_include_literal_int_symbol", "include_literal_str_symbol" => "array_include_literal_str_symbol", "include_literal_true_string" => "array_include_literal_true_string", "include_literal_false_string" => "array_include_literal_false_string", "include_literal_nil_string" => "array_include_literal_nil_string", "include_literal_true_symbol" => "array_include_literal_true_symbol", "include_literal_false_symbol" => "array_include_literal_false_symbol", "include_literal_nil_symbol" => "array_include_literal_nil_symbol", "include_literal_true" => "array_include_literal_true", "include_literal_false" => "array_include_literal_false", "include_nil_literal" => "array_include_nil_literal", "include_odd_zero" => "array_include_odd_zero", "include_positive_zero" => "array_include_positive_zero", "include_negative_zero" => "array_include_negative_zero", "include_positive_negative_zero" => "array_include_positive_negative_zero", "include_odd_even_zero" => "array_include_odd_even_zero", "include_odd_positive_zero" => "array_include_odd_positive_zero", "include_odd_negative_zero" => "array_include_odd_negative_zero", "include_even_positive_zero" => "array_include_even_positive_zero", "include_even_negative_zero" => "array_include_even_negative_zero", "include_odd_even_positive" => "array_include_odd_even_positive", "include_odd_even_negative" => "array_include_odd_even_negative", "include_odd_positive_negative" => "array_include_odd_positive_negative", "include_even_positive_negative" => "array_include_even_positive_negative", "contain_odd_even" => "array_contain_odd_even", "contain_odd_positive" => "array_contain_odd_positive", "contain_odd_odd" => "array_contain_odd_odd", "contain_even_even" => "array_contain_even_even", "contain_positive_negative" => "array_contain_positive_negative", "contain_positive_positive" => "array_contain_positive_positive", "contain_negative_negative" => "array_contain_negative_negative", "contain_zero_zero" => "array_contain_zero_zero", "contain_positive_zero" => "array_contain_positive_zero", "contain_negative_zero" => "array_contain_negative_zero", "contain_odd_zero" => "array_contain_odd_zero", "contain_even_zero" => "array_contain_even_zero", "contain_literal_even" => "array_contain_literal_even", "contain_literal_zero" => "array_contain_literal_zero", "contain_literal_odd" => "array_contain_literal_odd", "contain_literal_positive" => "array_contain_literal_positive", "contain_literal_negative" => "array_contain_literal_negative", "contain_literal_nil" => "array_contain_literal_nil", "contain_nil_be_nil" => "array_contain_nil_be_nil", "contain_be_nil_be_nil" => "array_contain_be_nil_be_nil", "contain_literal_falsey" => "array_contain_literal_falsey", "contain_false_falsey" => "array_contain_false_falsey", "contain_false_nil" => "array_contain_false_nil", "contain_true_nil" => "array_contain_true_nil", "contain_true_falsey" => "array_contain_true_falsey", "contain_true_truthy" => "array_contain_true_truthy", "contain_nil_truthy" => "array_contain_nil_truthy", "contain_false_truthy" => "array_contain_false_truthy", "contain_truthy_falsey" => "array_contain_truthy_falsey", "contain_truthy_truthy" => "array_contain_truthy_truthy", "contain_be_nil_truthy" => "array_contain_be_nil_truthy", "contain_nil_falsey" => "array_contain_nil_falsey", "contain_be_nil_falsey" => "array_contain_be_nil_falsey", "contain_falsey_falsey" => "array_contain_falsey_falsey", "contain_literal_truthy" => "array_contain_literal_truthy", "nil" => "nil_value", "non_nil" => "non_nil_value", "truthy" => "truthy_value", "empty" => "empty_value", "frozen" => "frozen_value", "exist" => "exist_value", "instance_of" => "instance_of_class", "kind_of" => "kind_of_class", "cover" => "range_cover", "respond_to" => "respond_to_method", "have_attributes" => "have_attributes", "falsey" => "falsey_value", "include_positive" => "array_include_positive", "include_negative" => "array_include_negative", "include_zero" => "array_include_zero", "all_odd" => "array_all_odd", "all_even" => "array_all_even", "all_positive" => "array_all_positive", "all_negative" => "array_all_negative", "all_zero" => "array_all_zero", "exclude_negative" => "array_exclude_negative", "exclude_positive" => "array_exclude_positive", "exclude_even" => "array_exclude_even", "exclude_zero" => "array_exclude_zero", "exclude_odd" => "array_exclude_odd", "exclude_odd_even" => "array_exclude_odd_even", "exclude_positive_negative" => "array_exclude_positive_negative", "exclude_even_zero" => "array_exclude_even_zero", "exclude_odd_zero" => "array_exclude_odd_zero", "exclude_positive_zero" => "array_exclude_positive_zero", "exclude_negative_zero" => "array_exclude_negative_zero", "exclude_odd_positive" => "array_exclude_odd_positive", "exclude_odd_negative" => "array_exclude_odd_negative", "exclude_even_positive" => "array_exclude_even_positive", "exclude_even_negative" => "array_exclude_even_negative", "exclude" => "array_exclude" }.fetch(artifact["domain"], "integer_constraints")
        report["scope"] = "recorded_inputs_only"
      else
        report["candidate_id"] = artifact["candidates"].first.fetch("candidate_id")
      end
      training = artifact.fetch("training_examples_checked").map { |row| row.fetch("input") }
      inputs = (training + family.replay_inputs(artifact, Random.new(opts[:seed]), opts[:trials])).uniq
      if %w[affine_bounds affine polynomial predicate].include?(artifact["domain"])
        types = artifact.fetch("argument_types") if artifact["domain"] == "predicate"
        model = RubyIntegerModel.new(File.binread(path), klass, method, inputs.first.size, report["candidate_id"],
                                     predicate_types: types)
        return report.merge("status" => "evidence_stale") unless model.report["source_sha256"] == report["source_sha256"]

        inputs |= model.probes
        report["implementation_model"] = model.report
      end
      Dir.mktmpdir("rule-replay") do |dir|
        generated = File.join(dir, "recovered.rb")
        source = family.lean_source(artifact)
        report["lean_sha256"] = Digest::SHA256.hexdigest(source)
        File.write(File.join(dir, "Recovered.lean"), source)
        if artifact["domain"] == "respond_to"
          actual = observe(dir, path, klass, method, inputs)
          return report.merge("status" => "evidence_stale") unless Digest::SHA256.file(path).hexdigest == report["source_sha256"]

          report["checked_inputs"] = inputs.size
          report["inputs_sha256"] = Digest::SHA256.hexdigest(JSON.generate(inputs))
          report["translation"] = "unsupported"
          report["translation_reason"] = "Ruby method tables are outside the verified Lean to Ruby subset"
          return check_respond_to(artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "hash_keys"
          actual = observe(dir, path, klass, method, inputs)
          return report.merge("status" => "evidence_stale") unless Digest::SHA256.file(path).hexdigest == report["source_sha256"]

          report["checked_inputs"] = inputs.size
          report["inputs_sha256"] = Digest::SHA256.hexdigest(JSON.generate(inputs))
          report["translation"] = "unsupported"
          report["translation_reason"] = "HashKey, Hash, and Symbol are outside the verified Lean to Ruby subset"
          return check_hash_keys(artifact, family, inputs, actual, report)
        end
        declarations = constraint_mode ? ["--decl", "accepts_output"] : []
        commands = [
          ["lean", "-R", dir, "-o", File.join(dir, "Recovered.olean"), File.join(dir, "Recovered.lean")],
          ["lake", "exe", "lean_ruby", "transpile", "--module", "Recovered", *declarations, "--ruby-module", "Recovered",
           "--standalone", "--out", generated]
        ]
        lean_path = [dir, File.join(ROOT, "vendor/ruby-lean/ruby-lean/.lake/build/lib/lean"),
                     File.join(ROOT, ".lake/build/lib/lean")].join(File::PATH_SEPARATOR)
        lean_output = nil
        commands.each do |command|
          output, status = Open3.capture2e({ "LEAN_PATH" => lean_path }, *command, chdir: ROOT)
          return report.merge("status" => "compile_failed", "diagnostic" => output) unless status.success?
          lean_output = output if command.first == "lean"
        end
        if %w[prefix exclude_prefix substring exclude_substring].include?(artifact["domain"]) ||
           OPTION_INT_LIST_FAMILIES.include?(artifact["domain"])
          theorem_axioms = Array(lean_output.to_s.scan(/'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/)).to_h do |name, values|
            [name, values.to_s.split(", ").reject(&:empty?)]
          end
          expected_theorems = source.scan(/^#print axioms ([A-Za-z_][A-Za-z0-9_.']*)/).flatten
          report["proof_theorems"] = theorem_axioms.keys
          report["proof_axioms"] = theorem_axioms.values.flatten.uniq
          missing_theorems = expected_theorems.reject do |name|
            theorem_axioms.key?(name) || theorem_axioms.keys.any? { |reported| reported.end_with?(".#{name}") }
          end
          unless missing_theorems.empty?
            return report.merge("status" => "axiom_audit_failed", "missing_theorem_audits" => missing_theorems)
          end
          row_checker_theorems = expected_theorems.grep(/\.accepts_output_row_|\Aaccepts_output_row_/)
          report["lean_checker_universal_on_recorded_inputs"] = !row_checker_theorems.empty?
          report["lean_checker_universal_theorems"] = row_checker_theorems
          report["lean_checker_universal_scope"] = "recorded_input_dispatch_to_generated_lean_family_expression"
          report["lean_checker_predicate_independent"] = false
          report["lean_checker_universal_output_type"] =
            if %w[prefix exclude_prefix substring exclude_substring].include?(artifact["domain"])
              "String"
            elsif OPTION_INT_LIST_FAMILIES.include?(artifact["domain"])
              "List (Option Int)"
            end
          unapproved = report.fetch("proof_axioms") - APPROVED_LEAN_AXIOMS
          unless unapproved.empty?
            return report.merge("status" => "axiom_audit_failed", "unapproved_axioms" => unapproved)
          end
        end
        report["generated_ruby_sha256"] = Digest::SHA256.file(generated).hexdigest
        actual = case artifact["domain"]
                 when "frozen" then observe_frozen(path, klass, method, inputs)
                 when "exist" then observe_exist(path, klass, method, inputs)
                 when "instance_of", "kind_of" then observe_class(path, klass, method, inputs)
                 when "have_attributes" then observe_attributes(path, klass, method, inputs, artifact)
                 else observe(dir, path, klass, method, inputs)
                 end
        return report.merge("status" => "evidence_stale") unless Digest::SHA256.file(path).hexdigest == report["source_sha256"]

        report["checked_inputs"] = inputs.size
        report["inputs_sha256"] = Digest::SHA256.hexdigest(JSON.generate(inputs))
        if OPTION_INT_LIST_FAMILIES.include?(artifact["domain"])
          return check_option_int_list_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[nil non_nil].include?(artifact["domain"])
          return check_option_unit_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "empty"
          return check_empty_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "frozen"
          return check_predicate_adt_family(dir, generated, artifact, family, inputs, actual, report,
                                             predicate: "frozen", encoding: "observed_frozen")
        end
        if artifact["domain"] == "exist"
          return check_predicate_adt_family(dir, generated, artifact, family, inputs, actual, report,
                                             predicate: "exist", encoding: "observed_exist")
        end
        if artifact["domain"] == "truthy"
          return check_truthy_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "cover"
          return check_cover_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[instance_of kind_of].include?(artifact["domain"])
          return check_class_family(dir, generated, artifact, family, inputs, actual, report,
                                    mode: artifact.fetch("domain"))
        end
        if artifact["domain"] == "have_attributes"
          return check_have_attributes_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[prefix exclude_prefix].include?(artifact["domain"])
          return check_prefix_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[substring exclude_substring].include?(artifact["domain"])
          return check_substring_family(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_nil"
          return check_contain_literal_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[contain_nil_be_nil contain_be_nil_be_nil].include?(artifact["domain"])
          return check_contain_nil_be_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "falsey"
          return check_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_falsey"
          return check_contain_literal_booleanish(dir, generated, artifact, family, inputs, actual, report,
                                                  option_encoding: "literal_falsey_list")
        end
        if artifact["domain"] == "contain_false_falsey"
          return check_contain_false_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_false_nil"
          return check_contain_false_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_true_nil"
          return check_contain_true_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_true_falsey"
          return check_contain_true_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_true_truthy"
          return check_contain_true_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_nil_truthy"
          return check_contain_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_false_truthy"
          return check_contain_false_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_truthy_falsey"
          return check_contain_truthy_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_truthy_truthy"
          return check_contain_truthy_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_be_nil_truthy"
          return check_contain_be_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_false_nil"
          return check_include_false_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_false_nil_literals"
          return check_include_false_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_true_nil"
          return check_include_true_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_true_nil_literals"
          return check_include_true_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_true_false"
          return check_include_true_false(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_true_falsey"
          return check_include_true_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_nil_truthy"
          return check_include_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_false_truthy"
          return check_include_false_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_truthy_falsey"
          return check_include_truthy_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_be_nil_truthy"
          return check_include_be_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[include_literal_nil include_literal_nil_literals].include?(artifact["domain"])
          return check_include_literal_nil(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_falsey"
          return check_include_literal_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_false_literals"
          return check_include_literal_false_literals(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_true_literals"
          return check_include_literal_true_literals(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_string"
          return check_include_literal_string(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_strings"
          return check_include_literal_strings(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_int_string"
          return check_include_literal_int_string(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_symbol"
          return check_include_literal_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_symbols"
          return check_include_literal_symbols(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_int_symbol"
          return check_include_literal_int_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_str_symbol"
          return check_include_literal_str_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_true_string"
          return check_include_literal_true_string(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_false_string"
          return check_include_literal_false_string(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_nil_string"
          return check_include_literal_nil_string(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_true_symbol"
          return check_include_literal_true_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_false_symbol"
          return check_include_literal_false_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_nil_symbol"
          return check_include_literal_nil_symbol(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_true"
          return check_include_literal_true(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_literal_false"
          return check_include_literal_false(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_nil_literal"
          return check_include_nil_literal(dir, generated, artifact, family, inputs, actual, report)
        end
        if %w[contain_nil_falsey contain_be_nil_falsey].include?(artifact["domain"])
          return check_contain_nil_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_falsey_falsey"
          return check_contain_falsey_falsey(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_truthy"
          return check_contain_literal_booleanish(dir, generated, artifact, family, inputs, actual, report,
                                                  option_encoding: "literal_truthy_list")
        end
        if artifact["domain"] == "parity"
          return check_parity(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include"
          return check_include(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_odd"
          return check_include_odd(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_odd_even"
          return check_include_odd_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_odd_even"
          return check_contain_odd_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_odd_positive"
          return check_contain_odd_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_odd_odd"
          return check_contain_odd_odd(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_even_even"
          return check_contain_even_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_positive_negative"
          return check_contain_positive_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_positive_positive"
          return check_contain_positive_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_negative_negative"
          return check_contain_negative_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_zero_zero"
          return check_contain_zero_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_positive_zero"
          return check_contain_positive_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_negative_zero"
          return check_contain_negative_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_odd_zero"
          return check_contain_odd_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_even_zero"
          return check_contain_even_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_even"
          return check_contain_literal_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_zero"
          return check_contain_literal_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_odd"
          return check_contain_literal_odd(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_positive"
          return check_contain_literal_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "contain_literal_negative"
          return check_contain_literal_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_even"
          return check_include_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_positive"
          return check_include_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_negative"
          return check_include_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "include_zero"
          return check_include_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "all_odd"
          return check_all_odd(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "all_even"
          return check_all_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "all_positive"
          return check_all_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "all_negative"
          return check_all_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "all_zero"
          return check_all_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude_negative"
          return check_exclude_negative(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude_positive"
          return check_exclude_positive(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude_even"
          return check_exclude_even(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude_zero"
          return check_exclude_zero(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude_odd"
          return check_exclude_odd(dir, generated, artifact, family, inputs, actual, report)
        end
        if artifact["domain"] == "exclude"
          return check_exclude(dir, generated, artifact, family, inputs, actual, report)
        end
        if constraint_mode
          return check_constraints(dir, generated, artifact, family, inputs, actual, report)
        end

        translated = observe(dir, generated, "Recovered", "candidate_0", inputs)
        evaluator = family.evaluators(artifact).first.fetch("eval")
        expected = inputs.map { |input| evaluator.call(input) }
        if translated != expected
          return report.merge("status" => "translation_mismatch", "counterexample" => difference(inputs, expected, translated))
        end
        mismatch = difference(inputs, translated, actual)
        if mismatch
          if model && model.report["status"] == "extracted"
            model.report["status"] = "not_checked_due_to_runtime_mismatch"
          end
          status = mismatch["observed"].is_a?(Hash) ? "unknown" : "counterexample"
          report.merge("status" => status, "counterexample" => mismatch)
        else
          model&.prove(source, ROOT, inputs, actual)
          return report.merge("status" => "evidence_stale") unless Digest::SHA256.file(path).hexdigest == report["source_sha256"]

          report.merge("status" => "matched_on_probes")
        end
      end
    end

    def compare_lookup(artifact, family, path, klass, method, report)
      report["comparison_mode"] = "lookup_table"
      report["scope"] = "recorded_inputs_only"
      source = family.lean_source(artifact)
      report["lean_sha256"] = Digest::SHA256.hexdigest(source)
      _out, err, lean = Open3.capture3("lean", "--stdin", stdin_data: source)
      return report.merge("status" => "lean_check_failed", "diagnostic" => err) unless lean.success?

      inputs = family.replay_inputs(artifact, Random.new(0), 0)
      Dir.mktmpdir("lookup-replay") do |dir|
        actual = observe(dir, path, klass, method, inputs)
        return report.merge("status" => "evidence_stale") unless Digest::SHA256.file(path).hexdigest == report["source_sha256"]

        expected = inputs.map { |input| family.evaluators(artifact).first.fetch("eval").call(input) }
        report["checked_inputs"] = inputs.size
        mismatch = difference(inputs, expected, actual)
        if mismatch
          status = mismatch["observed"].is_a?(Hash) ? "unknown" : "counterexample"
          report.merge("status" => status, "counterexample" => mismatch)
        else
          report.merge("status" => "matched_on_probes")
        end
      end
    end

    def check_parity(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Integer) ? actual[i] : 0))
        values.concat([0, 1, 8, 9])
        values << actual[i] if actual[i].is_a?(Integer)
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(constraints.fetch(args[0...-1]).fetch("parity"), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.accepts?(constraint.fetch("parity"), value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Integer)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_substring(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.holds?(constraint, value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(String)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_hash_keys(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.holds?(constraint, value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if family.tagged_hash?(value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.flat_map { |input| [nil, false, true].map { |value| input + [value] } }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "bool_scalar")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) unless value.is_a?(Hash)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    ATTRIBUTE_RUNNER = <<~'RUBY_SOURCE'
      require "json"
      file, klass, method, output = ARGV
      payload = JSON.parse(STDIN.read)
      require file
      target = Object.const_get(klass)
      values = payload.fetch("inputs").map.with_index do |args, index|
        value = target.public_send(method, *args)
        names = payload.fetch("names").fetch(index)
        entries = names.filter_map do |name|
          next unless value.respond_to?(name)

          attr = value.public_send(name)
          encoded = attr.is_a?(Integer) || attr.nil? || attr == true || attr == false || attr.is_a?(String) ? attr : { "unsupported_type" => attr.class.name }
          { "key" => { "type" => "symbol", "name" => name }, "value" => encoded }
        end
        { "type" => "hash", "entries" => entries, "responded" => names.all? { |name| value.respond_to?(name) } }
      rescue StandardError => e
        { "exception" => e.class.name }
      end
      File.write(output, JSON.generate(values))
    RUBY_SOURCE

    def observe_attributes(file, klass, method, inputs, artifact)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      names = inputs.map { |args| (constraints.fetch(args)["attributes"] || {}).keys }
      Dir.mktmpdir("attr-replay") do |dir|
        path = File.join(dir, "values.json")
        _out, err, status = Open3.capture3(RbConfig.ruby, "-e", ATTRIBUTE_RUNNER, "--", file, klass, method, path,
                                           stdin_data: JSON.generate({ "inputs" => inputs, "names" => names }))
        raise ArgumentError, "attribute replay failed: #{err.lines.first}" unless status.success? && File.file?(path)

        values = JSON.parse(File.read(path))
        raise ArgumentError, "incomplete attribute replay" unless values.is_a?(Array) && values.size == inputs.size

        values
      end
    end

    def check_have_attributes(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if value.is_a?(Hash) && value["responded"] && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        if value.is_a?(Hash) && value["exception"]
          unknown ||= failure
        elsif value.is_a?(Hash) && Array(value["entries"]).any? { |entry| entry["value"].is_a?(Hash) && entry["value"].key?("unsupported_type") }
          unknown ||= failure
        else
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_non_nil(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value) && !(value.is_a?(Hash) && value.key?("exception"))

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.nil?

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_class(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if family.live_observation?(value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    CLASS_RUNNER = <<~'RUBY_SOURCE'
      require "json"
      file, klass, method, output = ARGV
      inputs = JSON.parse(STDIN.read)
      require file
      target = Object.const_get(klass)
      values = inputs.map do |args|
        value = target.public_send(method, *args)
        name = value.class.name
        ancestors = value.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? }
        { "class" => (name if name.is_a?(String) && !name.empty?), "ancestors" => ancestors }
      rescue StandardError => e
        { "exception" => e.class.name }
      end
      File.write(output, JSON.generate(values))
    RUBY_SOURCE

    def observe_class(file, klass, method, inputs)
      Dir.mktmpdir("class-replay") do |dir|
        path = File.join(dir, "values.json")
        _out, err, status = Open3.capture3(RbConfig.ruby, "-e", CLASS_RUNNER, "--", file, klass, method, path,
                                           stdin_data: JSON.generate(inputs))
        raise ArgumentError, "class replay failed: #{err.lines.first}" unless status.success? && File.file?(path)

        values = JSON.parse(File.read(path))
        raise ArgumentError, "incomplete class replay" unless values.is_a?(Array) && values.size == inputs.size

        values
      end
    end

    def check_respond_to(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if family.serializable?(value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_cover(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if family.range?(value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    FROZEN_RUNNER = <<~'RUBY_SOURCE'
      require "json"
      file, klass, method, output = ARGV
      inputs = JSON.parse(STDIN.read)
      require file
      target = Object.const_get(klass)
      values = inputs.map do |args|
        value = target.public_send(method, *args)
        { "frozen" => value.frozen? }
      rescue StandardError => e
        { "exception" => e.class.name }
      end
      File.write(output, JSON.generate(values))
    RUBY_SOURCE

    def observe_frozen(file, klass, method, inputs)
      Dir.mktmpdir("frozen-replay") do |dir|
        path = File.join(dir, "values.json")
        _out, err, status = Open3.capture3(RbConfig.ruby, "-e", FROZEN_RUNNER, "--", file, klass, method, path,
                                           stdin_data: JSON.generate(inputs))
        raise ArgumentError, "frozen replay failed: #{err.lines.first}" unless status.success? && File.file?(path)

        values = JSON.parse(File.read(path))
        raise ArgumentError, "incomplete frozen replay" unless values.is_a?(Array) && values.size == inputs.size

        values
      end
    end

    def check_frozen(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Hash) && value["frozen"] == false

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    EXIST_RUNNER = <<~'RUBY_SOURCE'
      require "json"
      file, klass, method, output = ARGV
      inputs = JSON.parse(STDIN.read)
      require file
      target = Object.const_get(klass)
      values = inputs.map do |args|
        value = target.public_send(method, *args)
        responds = value.respond_to?(:exist?)
        { "exist" => responds && value.exist? == true, "responds" => responds }
      rescue StandardError => e
        { "exception" => e.class.name }
      end
      File.write(output, JSON.generate(values))
    RUBY_SOURCE

    def observe_exist(file, klass, method, inputs)
      Dir.mktmpdir("exist-replay") do |dir|
        path = File.join(dir, "values.json")
        _out, err, status = Open3.capture3(RbConfig.ruby, "-e", EXIST_RUNNER, "--", file, klass, method, path,
                                           stdin_data: JSON.generate(inputs))
        raise ArgumentError, "exist replay failed: #{err.lines.first}" unless status.success? && File.file?(path)

        values = JSON.parse(File.read(path))
        raise ArgumentError, "incomplete exist replay" unless values.is_a?(Array) && values.size == inputs.size

        values
      end
    end

    def check_exist(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Hash) && value["exist"] == false && !value.key?("exception")

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_empty(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value) && !(value.is_a?(Hash) && value.key?("exception"))

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if family.serializable?(value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_truthy(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value) && !(value.is_a?(Hash) && value.key?("exception"))

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.nil? || value == false

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_nil(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) unless value.is_a?(Hash)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_odd_even(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| member.is_a?(Integer) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_positive_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.signed_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_even_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.even_or_zero_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_odd_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.odd_or_zero_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_positive_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.positive_or_zero_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_negative_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.negative_or_zero_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_odd_positive(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.odd_or_positive_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_odd_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.odd_or_negative_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_even_positive(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.even_or_positive_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_even_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && value.any? { |member| family.even_or_negative_member?(member) }
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_positive_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_positive_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_negative_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_positive_negative_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_even_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_positive_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_negative_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_even_positive_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_even_negative_zero(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_even_positive(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_even_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_positive_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_even_positive_negative(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_prefix(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.holds?(constraint, value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(String)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_option_int_list_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        constraint = constraints.fetch(input)
        witnesses = family.respond_to?(:witnesses) ? family.witnesses(constraint) : []
        random = Random.new(OPTION_INT_LIST_DIFFERENTIAL_SEED)
        random_outputs = OPTION_INT_LIST_RANDOM_PROBES_PER_INPUT.times.map do
          Array.new(random.rand(0..6)) do
            random.rand(0..3).zero? ? nil : random.rand(-3..3)
          end
        end
        (witnesses + OPTION_INT_LIST_OUTPUT_PROBES + random_outputs).select { |value| option_int_list?(value) }.uniq.map { |value| [*input, value] }
      end.uniq
      checked = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "int_list")
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      oracle_rows = probes.zip(expected)
      baseline_probes = inputs.flat_map do |input|
        constraint = constraints.fetch(input)
        witnesses = family.respond_to?(:witnesses) ? family.witnesses(constraint) : []
        (witnesses + OPTION_INT_LIST_OUTPUT_PROBES).select { |value| option_int_list?(value) }.uniq.map { |value| [*input, value] }
      end.uniq
      report["differential_probe_seed"] = OPTION_INT_LIST_DIFFERENTIAL_SEED
      report["generated_differential_probes"] = probes.count { |probe| !baseline_probes.include?(probe) }
      report["differential_oracle_sha256"] = Digest::SHA256.hexdigest(JSON.generate(oracle_rows))
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      mismatch_index = checked.each_index.find { |index| checked[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => checked[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      unknown = nil
      inputs.each_with_index do |input, index|
        value = actual[index]
        constraint = constraints.fetch(input)
        if option_int_list?(value) && !family.holds?(constraint, value)
          return report.merge("status" => "counterexample",
                              "counterexample" => { "input" => input, "expected" => constraint, "observed" => value })
        end
        unknown ||= { "input" => input, "expected" => constraint, "observed" => value } unless option_int_list?(value)
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_option_unit_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      output_probes = [nil, false, true, 0, "value", []]
      probes = inputs.flat_map { |input| output_probes.map { |value| [*input, value] } }.uniq
      checked = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "unit_scalar")
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = checked.each_index.find { |index| checked[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => checked[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      unknown = nil
      inputs.each_with_index do |input, index|
        value = actual[index]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) unless value.is_a?(Hash)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_empty_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      outputs = [[], "", {}, [1], "value", { "key" => 1 }, nil, 0]
      probes = inputs.flat_map { |input| outputs.map { |value| [*input, value] } }.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "observed_empty")
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      check_empty(artifact, family, inputs, actual, report)
    end

    def check_predicate_adt_family(dir, generated, artifact, family, inputs, actual, report, predicate:, encoding:)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      outputs = [true, false]
      probes = inputs.flat_map { |input| outputs.map { |value| [*input, value] } }.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: encoding)
      expected = probes.map do |probe|
        constraints.fetch(probe[0...-1]).fetch("predicate") == predicate && probe.last == (predicate == "frozen" || predicate == "exist")
      end
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      predicate == "frozen" ? check_frozen(artifact, family, inputs, actual, report) : check_exist(artifact, family, inputs, actual, report)
    end

    def check_truthy_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      outputs = [nil, false, true, 0, "", []]
      probes = inputs.flat_map { |input| outputs.map { |value| [*input, value] } }.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "observed_truthy")
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      check_truthy(artifact, family, inputs, actual, report)
    end

    def check_cover_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        covered = constraints.fetch(input).fetch("covered")
        [family.range_hash(covered, covered), family.range_hash(covered + 1, covered + 2),
         family.range_hash(covered - 1, covered, true), family.range_hash(covered - 1, covered + 1)].map do |range|
          [*input, range]
        end
      end.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "int_range")
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      check_cover(artifact, family, inputs, actual, report)
    end

    def check_class_family(dir, generated, artifact, family, inputs, actual, report, mode:)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        row = constraints.fetch(input)
        observed = actual[inputs.index(input)]
        next [] unless family.live_observation?(observed)

        expected_name = row.fetch("class_name")
        other_name = mode == "instance_of" ? (observed.fetch("class") == expected_name ? (expected_name == "Integer" ? "String" : "Integer") : observed.fetch("class")) :
          (Array(observed["ancestors"]).include?(expected_name) ? "RailsFormalMissingClass" : expected_name)
        [observed.fetch("class"), Array(observed["ancestors"]), expected_name,
         observed.fetch("class"), Array(observed["ancestors"]), other_name]
      end
      probe_rows = probes.each_slice(3).to_a
      translated = observe(dir, generated, "Recovered", "accepts_output", probe_rows)
      expected = probe_rows.map { |observed_class, ancestors, class_name| mode == "instance_of" ? observed_class == class_name : ancestors.include?(class_name) }
      report["checked_output_probes"] = probe_rows.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "probe" => probe_rows[mismatch_index],
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      check_class(artifact, family, inputs, actual, report)
    end

    def check_have_attributes_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        required = constraints.fetch(input).fetch("attributes").to_a
        wrong = required.map { |name, value| [name, value + 1] }
        [required, [], wrong].uniq.map { |pairs| [*input, pairs] }
      end.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes, option_encoding: "attributes")
      expected = probes.map do |probe|
        required = constraints.fetch(probe[0...-1]).fetch("attributes").to_a
        pairs = probe.last
        required.all? { |pair| pairs.include?(pair) }
      end
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      check_have_attributes(artifact, family, inputs, actual, report)
    end

    def check_prefix_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        constraint = constraints.fetch(input)
        rows = Array(constraint["constraints"] || [constraint])
        needles = rows.map { |row| row.fetch("needle") }
        sentinel = string_sentinel(needles)
        negative = sentinel * (needles.map(&:length).max.to_i + 1)
        outputs = [constraint.fetch("observed"), *family.witnesses(constraint), negative].uniq
        outputs.map { |output| [*input, output] }
      end.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      return translation_probe_report(probes, translated, expected, report) do
        check_prefix(artifact, family, inputs, actual, report)
      end
    end

    def check_substring_family(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row.fetch("input"), row] }
      probes = inputs.flat_map do |input|
        constraint = constraints.fetch(input)
        needles = family.needles_of(constraint)
        sentinel = string_sentinel(needles)
        negative = sentinel * (needles.map(&:length).max.to_i + 1)
        outputs = [constraint.fetch("observed"), *family.witnesses(constraint), negative].uniq
        outputs.map { |output| [*input, output] }
      end.uniq
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |probe| family.holds?(constraints.fetch(probe[0...-1]), probe.last) }
      return translation_probe_report(probes, translated, expected, report) do
        check_substring(artifact, family, inputs, actual, report)
      end
    end

    def string_sentinel(needles)
      (0..255).map(&:chr).find { |candidate| Array(needles).none? { |needle| needle.include?(candidate) } } || "\uE000"
    end

    def translation_probe_report(probes, translated, expected, report)
      report["checked_output_probes"] = probes.size
      report["accepted_output_probes"] = expected.count(true)
      report["rejected_output_probes"] = expected.count(false)
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      mismatch_index = translated.each_index.find { |index| translated[index] != expected[index] }
      if mismatch_index
        probe = probes.fetch(mismatch_index)
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => { "input" => probe[0...-1], "output" => probe.last,
                                                   "expected" => expected[mismatch_index],
                                                   "observed" => translated[mismatch_index] })
      end

      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      yield
    end

    def option_int_list?(value)
      value.is_a?(Array) && value.all? { |member| member.nil? || member.is_a?(Integer) }
    end

    def check_exclude(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << constraints.fetch(input).fetch("excluded")
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(constraints.fetch(args[0...-1]).fetch("excluded"), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.accepts?(constraint.fetch("excluded"), value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_odd(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 3]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [2, 4]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 3]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, -1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_odd_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 3]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_odd_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array) && !family.unresolved?(actual[i])
        values << [1, -2]
        values << [2, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_odd_odd(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_even_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_positive_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_positive_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_negative_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, -1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_zero_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_positive_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_negative_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_odd_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_even_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        constraint = constraints.fetch(input)
        values = family.witnesses(constraint.merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [constraint.fetch("literal") + 1, constraint.fetch("literal") + 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_booleanish(dir, generated, artifact, family, inputs, actual, report, option_encoding:)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [literal], [literal, literal], [literal, nil, nil], [literal, false]])
        if option_encoding == "literal_truthy_list"
          values.concat([[literal, true], [literal, "truthy"], [literal, []], [literal, 0]])
        else
          values << [literal, nil]
        end
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: option_encoding)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false
      if option_encoding == "literal_falsey_list"
        check_contain_literal_falsey(artifact, family, inputs, actual, report)
      else
        check_contain_literal_truthy(artifact, family, inputs, actual, report)
      end
    end

    def check_contain_literal_truthy(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_false_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [false], [nil], [nil, nil], [false, 0], [0, false], [false, false, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_false_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [false], [nil], [false, false], [nil, nil], [false, 0], [0, nil], [false, nil, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_true_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [nil], [true, true], [nil, nil], [true, false], [true, 0], [0, nil], [true, nil, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_true_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [false], [nil], [true, true], [false, false], [nil, nil], [true, 0], [0, false], [true, false, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_true_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [false], [nil], [true, true], [true, 0], [true, ""], [1, true],
                       [true, false], [true, nil], [false, true], [1, 2], [true, 1, 0]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "true_or_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_false_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [false], [true], [nil], [false, false], [false, 0], [false, ""], [1, false],
                       [false, nil], [nil, false], [1, 2], [false, 1, 0]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_truthy_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [1], [false], [nil], [1, 0], [false, false], [nil, nil], [1, false],
                       [false, 1], [1, nil], [nil, 1], [1, false, 0]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_truthy_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [1], [false], [nil], [1, 0], [0, 1], [1, false], [1, nil],
                       [true, true], [false, false], [1, 0, true]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_be_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [1], [nil], [false], [1, nil], [nil, 1], [1, false], [nil, nil],
                       [true, nil], [0, nil], [1, nil, 0]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [nil], [false], [true], [nil, nil], [nil, 0], [nil, ""], [1, nil],
                       [nil, false], [false, nil], [1, 2], [nil, 1, 0]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_true_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [nil], [true, true], [nil, nil], [true, false], [true, 0], [0, nil],
                       [true, nil, 1], [1, true, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if value.is_a?(Array) && family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_true_false(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [false], [true, true], [false, false], [true, nil], [false, nil],
                       [true, 0], [0, false], [true, false, 1], [1, true, false]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if value.is_a?(Array) && family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_true_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [true], [false], [nil], [true, true], [false, false], [nil, nil], [false, nil],
                       [true, 0], [0, false], [true, false, 1], [true, nil, 1], [1, true, false]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if value.is_a?(Array) && family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [nil], [false], [true], [nil, nil], [nil, 0], [nil, ""], [1, nil],
                       [nil, false], [false, nil], [1, 2], [nil, 1, 0], [nil, false, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_false_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [false], [true], [nil], [false, false], [false, 0], [false, ""], [1, false],
                       [false, nil], [nil, false], [1, 2], [false, 1, 0], [false, false, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_truthy_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [1], [false], [nil], [1, 0], [false, false], [nil, nil], [1, false],
                       [false, 1], [1, nil], [nil, 1], [1, false, 0], [true, false, 1]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_be_nil_truthy(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [1], [nil], [false], [1, nil], [nil, 1], [1, false], [nil, nil],
                       [nil, false], [1, nil, 0], [true, nil, false]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_truthy_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_false_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [false], [nil], [false, false], [nil, nil], [false, 0], [0, nil],
                       [false, nil, 1], [1, false, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        if value.is_a?(Array) && family.serialized_completely?(value) && !family.accepts?(value)
          return report.merge("status" => "counterexample", "counterexample" => failure)
        end
        next if value.is_a?(Array) && family.serialized_completely?(value) && family.holds?(constraints.fetch(input), value)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_true_literals(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [literal], [true], [false], [nil], [literal, true], [true, literal], [literal, false],
                       [true, false], [literal, 0], [literal + 1, true], [literal, true, 0], [literal, literal]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_true_nil_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_string(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [needle], [extra], [needle, extra], [extra, needle], [needle, 1], [needle, nil],
                       [needle, []], [needle, needle], ["other"]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needle") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "needle_member_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_strings(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needles = constraint.fetch("needles")
        extra = family.extra_member(needles)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], needles, needles.reverse, [needles.first], needles + [extra], [extra] + needles,
                       needles + [1], needles + [nil], needles + [[]], needles + [needles.first], ["other"]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needles") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "needle_index_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_int_string(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [literal + 1, needle],
                       [literal, "other"]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "int_or_str_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [needle], [extra], [needle, extra], [extra, needle], [needle, 1], [needle, nil],
                       [needle, []], [needle, needle], [family.tagged("other")], [needle.fetch("name")]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needle") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "symbol_member_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_symbols(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needles = constraint.fetch("needles")
        extra = family.extra_member(needles)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], needles, needles.reverse, [needles.first], needles + [extra], [extra] + needles,
                       needles + [1], needles + [nil], needles + [[]], needles + [needles.first],
                       [family.extra_member(needles).merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needles") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "needle_index_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_int_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [literal + 1, needle],
                       [literal, needle.merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "int_or_sym_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_str_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []],
                       [literal + "x", needle], [literal, needle.merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "str_or_sym_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_true_string(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [false, needle],
                       [literal, "other"]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "true_or_str_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_false_string(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [true, needle],
                       [nil, needle], [literal, "other"]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "false_or_str_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_nil_string(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, false], [literal, needle, []], [false, needle],
                       [true, needle], [literal, "other"]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "nil_or_str_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_true_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [false, needle],
                       [literal, "ok"], [literal, needle.merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "true_or_sym_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_false_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, nil], [literal, needle, []], [true, needle], [nil, needle],
                       [literal, "ok"], [literal, needle.merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "false_or_sym_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_nil_symbol(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        literal = constraint.fetch("literal")
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [literal], [needle], [literal, needle], [needle, literal], [literal, needle, extra],
                       [literal, needle, 0], [literal, needle, false], [literal, needle, []], [false, needle], [true, needle],
                       [literal, "ok"], [literal, needle.merge("name" => "other")]])
        values.uniq.map { |value| input + [value] }
      end
      mixed = probes.map { |args| constraint = constraints.fetch(args[0...-1]); [constraint.fetch("literal"), constraint.fetch("needle")] }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "nil_or_sym_list", needles: mixed)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_true(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [needle], [extra], [needle, extra], [extra, needle], [needle, 1], [needle, nil],
                       [needle, []], [needle, needle], ["true"]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needle") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "true_member_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_false(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [needle], [extra], [needle, extra], [extra, needle], [needle, 1], [needle, nil],
                       [needle, []], [needle, needle], ["false"]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needle") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "false_member_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_nil_literal(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        needle = constraint.fetch("needle")
        extra = family.extra_member(needle)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [needle], [extra], [needle, extra], [extra, needle], [needle, 1], [needle, false],
                       [needle, []], [needle, needle], ["nil"]])
        values.uniq.map { |value| input + [value] }
      end
      needles = probes.map { |args| constraints.fetch(args[0...-1]).fetch("needle") }
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "nil_literal_member_list", needles: needles)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_nil_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [nil], [false], [false, false], [nil, 0], [0, nil], [nil, nil, false]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_falsey_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [nil], [false], [false, 0], [0, false], [nil, 0], [false, false, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_falsey(artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_falsey(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [literal], [false], [nil], [literal, false], [false, literal], [literal, nil],
                       [nil, literal], [literal, 0], [literal + 1, false], [literal, false, 0], [literal, literal]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_false_literals(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [literal], [false], [nil], [literal, false], [false, literal], [literal, nil],
                       [nil, literal], [literal, 0], [literal + 1, false], [literal, false, 0], [literal, literal]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "literal_falsey_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_literal_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [literal], [nil], [literal, nil], [nil, literal], [literal, literal],
                       [literal + 1, nil], [literal, nil, 0], [nil, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "int_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        literal = constraint.fetch("literal")
        values.concat([[], [nil], [nil, nil, nil], [literal, literal], [literal, nil, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes,
                           option_encoding: "int_list")
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_nil_be_nil(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, index|
        constraint = constraints.fetch(input)
        observed = family.serialized_completely?(actual[index]) ? actual[index] : []
        values = family.witnesses(constraint.merge("observed" => observed))
        values.concat([[], [nil], [nil, nil, nil], [nil, nil, nil, nil]])
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      unless translated == expected
        return report.merge("status" => "translation_mismatch", "translation" => "mismatch_on_probes",
                            "counterexample" => difference(probes, expected, translated))
      end
      report["translation"] = "verified_on_probes"
      report["translation_scope"] = "finite_generated_checker_output_probes"
      report["universal_translation_verified"] = false

      unknown = nil
      inputs.each_with_index do |input, index|
        value = actual[index]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        constraint = constraints.fetch(input)
        values = family.witnesses(constraint.merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array) && !family.unresolved?(actual[i])
        values << [constraint.fetch("literal"), 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        constraint = constraints.fetch(input)
        values = family.witnesses(constraint.merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array) && !family.unresolved?(actual[i])
        values << [constraint.fetch("literal"), 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_odd(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        constraint = constraints.fetch(input)
        values = family.witnesses(constraint.merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array) && !family.unresolved?(actual[i])
        values << [constraint.fetch("literal") + 2, constraint.fetch("literal") + 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_contain_literal_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        constraint = constraints.fetch(input)
        values = family.witnesses(constraint.merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array) && !family.unresolved?(actual[i])
        values << [constraint.fetch("literal") + 1, constraint.fetch("literal") + 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.holds?(constraints.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.holds?(constraints.fetch(input), value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "unknown", "unresolved" => failure) if family.unresolved?(value)
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_odd_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 3]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_all_odd(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_all_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_all_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_all_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, -1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 0]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_even(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, 2]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_positive(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [-1, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_exclude_negative(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [1, -1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_all_zero(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << [0, 1]
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        next if family.accepts?(value)

        failure = { "input" => input, "expected" => constraints.fetch(input), "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_include(dir, generated, artifact, family, inputs, actual, report)
      constraints = artifact.fetch("constraints").to_h { |row| [row["input"], row] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = family.witnesses(constraints.fetch(input).merge("observed" => actual[i].is_a?(Array) ? actual[i] : []))
        values << actual[i] if actual[i].is_a?(Array)
        values << constraints.fetch(input).fetch("members")
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(constraints.fetch(args[0...-1]).fetch("members"), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        constraint = constraints.fetch(input)
        next if family.accepts?(constraint.fetch("members"), value)

        failure = { "input" => input, "expected" => constraint, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Array)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def check_constraints(dir, generated, artifact, family, inputs, actual, report)
      intervals = artifact.fetch("intervals").to_h { |r| [r["input"], r] }
      rows = artifact.fetch("training_examples_checked").group_by { |r| r["input"] }
      probes = inputs.each_with_index.flat_map do |input, i|
        values = rows.fetch(input).flat_map do |row|
          bound = row.fetch("output")
          [bound - 1, bound, bound + 1]
        end
        values.concat(family.witnesses(intervals.fetch(input)))
        values << actual[i] if actual[i].is_a?(Integer)
        values.uniq.map { |value| input + [value] }
      end
      translated = observe(dir, generated, "Recovered", "accepts_output", probes)
      expected = probes.map { |args| family.accepts?(intervals.fetch(args[0...-1]), args.last) }
      report["checked_output_probes"] = probes.size
      if translated != expected
        return report.merge("status" => "translation_mismatch", "counterexample" => difference(probes, expected, translated))
      end

      unknown = nil
      inputs.each_with_index do |input, i|
        value = actual[i]
        interval = intervals.fetch(input)
        next if family.accepts?(interval, value)

        failure = { "input" => input, "expected" => interval, "observed" => value }
        return report.merge("status" => "counterexample", "counterexample" => failure) if value.is_a?(Integer)

        unknown ||= failure
      end
      return report.merge("status" => "unknown", "unresolved" => unknown) if unknown

      report.merge("status" => "matched_on_probes")
    end

    def observe(dir, file, klass, method, inputs, option_encoding: nil, needles: nil)
      path = File.join(dir, "values.json")
      env = {}
      env["LEAN_RUBY_OPTION_ENCODING"] = option_encoding if option_encoding
      env["LEAN_RUBY_NEEDLES"] = JSON.generate(needles) if needles
      _out, err, status = Open3.capture3(env, RbConfig.ruby, "-e", RUNNER, "--", file, klass, method, path,
                                         stdin_data: JSON.generate(inputs))
      raise ArgumentError, "replay failed: #{err.lines.first}" unless status.success? && File.file?(path)

      values = JSON.parse(File.read(path))
      File.delete(path)
      raise ArgumentError, "incomplete replay" unless values.is_a?(Array) && values.size == inputs.size

      values
    end

    def difference(inputs, expected, actual)
      i = inputs.each_index.find { |index| actual[index] != expected[index] }
      { "input" => inputs[i], "expected" => expected[i], "observed" => actual[i] } if i
    end
  end
end
