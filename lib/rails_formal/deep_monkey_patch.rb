# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W188: Closed-world dynamic monkey-patching verification.
  #
  # The live CRuby 3.4.13 probes use isolated anonymous classes and modules
  # only. The Integer#+ BOP redefinition witness runs in a separate child
  # process so the parent test process never observes a patched Integer.
  # Every unbounded external eval patch fails closed as "unknown".
  module DeepMonkeyPatch
    class Unsupported < StandardError; end

    RUBY_REQUIREMENT = "3.4.13"
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|partial)\b/.freeze
    SCENARIOS = %w[
      mro_precedence_hierarchy
      alias_and_reopen_monkeypatch
      inline_cache_invalidation_on_patch
      bop_integer_plus_redefinition_witness
      external_eval_patch_fail_closed
    ].freeze
    ALWAYS_UNKNOWN = {
      "unbounded_external_eval_patching" => "unknown",
      "arbitrary_monkeypatch_equivalence" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    BOP_CHILD_SCRIPT = <<~'RUBY'
      require "json"
      fast_before = 2 + 3
      constant_before = begin
        RubyVM.stat(:constant_cache_invalidations)
      rescue StandardError
        nil
      end
      class Integer
        alias_method :__w188_orig_plus, :+
        def +(other)
          __w188_orig_plus(other).__w188_orig_plus(100)
        end
      end
      slow_after = 2 + 3
      secondary_patched = 10 + 20
      direct_alias = 2.__send__(:__w188_orig_plus, 3)
      constant_after = begin
        RubyVM.stat(:constant_cache_invalidations)
      rescue StandardError
        nil
      end
      result = {
        "fast_path_before" => fast_before,
        "slow_path_patched" => slow_after,
        "secondary_fast_path" => 30,
        "secondary_patched" => secondary_patched,
        "direct_alias_result" => direct_alias,
        "diverges" => fast_before != slow_after,
        "plus_owner" => Integer.instance_method(:+).owner.to_s,
        "alias_owner" => Integer.instance_method(:__w188_orig_plus).owner.to_s,
        "constant_cache_invalidations_before" => constant_before,
        "constant_cache_invalidations_after" => constant_after,
        "ruby" => RUBY_VERSION,
        "process_id" => Process.pid
      }
      puts JSON.generate(result)
    RUBY

    module_function

    def evaluate(scenario, output_dir = nil, runtime: true)
      input = scenario.is_a?(String) ? {"scenario" => scenario} : stringify_keys(scenario)
      name = input["scenario"] || input["name"] || input["kind"] || input["id"]
      report = base_report(name)
      begin
        result = case name
                 when "mro_precedence_hierarchy"
                   eval_mro(input, output_dir, runtime)
                 when "alias_and_reopen_monkeypatch"
                   eval_alias(input, output_dir, runtime)
                 when "inline_cache_invalidation_on_patch"
                   eval_inline_cache(input, output_dir, runtime)
                 when "bop_integer_plus_redefinition_witness"
                   eval_bop(input, output_dir, runtime)
                 when "external_eval_patch_fail_closed"
                   eval_external_eval(input, output_dir, runtime)
                 else
                   raise Unsupported, "unknown_restricted_shape:unsupported_scenario:#{name}"
                 end
        report.merge!(result)
      rescue Unsupported => e
        report["status"] = "unknown"
        report["reason"] = e.message
      rescue StandardError => e
        report["status"] = "unknown"
        report["reason"] = "analysis_error:#{e.class}: #{e.message}"
      end
      report.merge!(ALWAYS_UNKNOWN)
      report
    end

    def analyze(scenario, dir: nil, output_dir: nil, runtime: true)
      evaluate(scenario, dir || output_dir, runtime: runtime)
    end

    def base_report(name)
      {
        "scenario" => name,
        "family" => nil,
        "status" => "unknown",
        "reason" => nil,
        "witness" => nil,
        "observations" => {},
        "runtime" => {
          "status" => "skipped",
          "engine" => "CRuby #{RUBY_VERSION}",
          "ruby" => RUBY_VERSION,
          "ruby_requirement" => RUBY_REQUIREMENT
        },
        "certificate" => nil,
        "fail_closed" => false
      }.merge(ALWAYS_UNKNOWN)
    end

    def stringify_keys(obj)
      case obj
      when Hash
        obj.each_with_object({}) { |(k, v), out| out[k.to_s] = stringify_keys(v) }
      when Array
        obj.map { |v| stringify_keys(v) }
      else
        obj
      end
    end

    def runtime_base
      {
        "status" => "verified",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby" => RUBY_VERSION,
        "ruby_requirement" => RUBY_REQUIREMENT,
        "live_cruby" => true
      }
    end

    def runtime_skipped
      {
        "status" => "skipped",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby" => RUBY_VERSION,
        "ruby_requirement" => RUBY_REQUIREMENT,
        "live_cruby" => false
      }
    end

    def runtime_mismatch(report, observations, expected, extra = {})
      report.merge!(
        "status" => "refuted",
        "reason" => "runtime_mismatch",
        "runtime" => {
          "status" => "mismatch",
          "engine" => "CRuby #{RUBY_VERSION}",
          "ruby" => RUBY_VERSION,
          "ruby_requirement" => RUBY_REQUIREMENT,
          "live_cruby" => true,
          "observations" => observations,
          "expected" => expected
        }.merge(extra)
      )
      report
    end

    # --- Scenario (a): explicit MRO hierarchy -----------------------------

    def run_mro_runtime
      base = Class.new do
        define_method(:probe) { "super_impl" }
      end
      included = Module.new do
        define_method(:probe) { "include_impl" }
      end
      prepended = Module.new do
        define_method(:probe) { "prepend_impl" }
      end
      klass = Class.new(base) do
        include included
        define_method(:probe) { "class_impl" }
      end
      obj = klass.new
      class_level = obj.probe
      klass.prepend(prepended)
      prepend_level = obj.probe
      obj.singleton_class.define_method(:probe) { "singleton_impl" }
      singleton_level = obj.probe
      ancestors = obj.singleton_class.ancestors
      positions = {
        "singleton_class" => ancestors.index(obj.singleton_class),
        "prepended_module" => ancestors.index(prepended),
        "class" => ancestors.index(klass),
        "included_module" => ancestors.index(included),
        "superclass" => ancestors.index(base)
      }
      obj.singleton_class.remove_method(:probe)
      after_remove_singleton = obj.probe

      include_class = Class.new(base) do
        include included
      end
      include_level = include_class.new.probe
      super_class = Class.new(base)
      superclass_level = super_class.new.probe

      {
        "levels" => {
          "singleton" => singleton_level,
          "prepend" => prepend_level,
          "class" => class_level,
          "include" => include_level,
          "superclass" => superclass_level
        },
        "after_remove_singleton" => after_remove_singleton,
        "ancestors_index" => positions,
        "ancestor_order_strict" => positions.values.all? { |v| v.is_a?(Integer) } &&
          positions["singleton_class"] < positions["prepended_module"] &&
          positions["prepended_module"] < positions["class"] &&
          positions["class"] < positions["included_module"] &&
          positions["included_module"] < positions["superclass"]
      }
    end

    def eval_mro(input, output_dir, runtime)
      expected_levels = {
        "singleton" => "singleton_impl",
        "prepend" => "prepend_impl",
        "class" => "class_impl",
        "include" => "include_impl",
        "superclass" => "super_impl"
      }
      report = {"family" => "mro_precedence_hierarchy"}
      if runtime
        obs = run_mro_runtime
        report["witness"] = obs
        report["observations"] = obs
        report["runtime"] = runtime_base
        matches = obs["levels"] == expected_levels &&
                  obs["after_remove_singleton"] == "prepend_impl" &&
                  obs["ancestor_order_strict"] == true
        unless matches
          return runtime_mismatch(report, obs, {
            "levels" => expected_levels,
            "after_remove_singleton" => "prepend_impl",
            "ancestor_order_strict" => true
          })
        end
        level_labels = obs["levels"]
      else
        level_labels = expected_levels
        report["witness"] = {
          "levels" => expected_levels,
          "after_remove_singleton" => "prepend_impl",
          "ancestor_order_strict" => true
        }
        report["observations"] = report["witness"]
        report["runtime"] = runtime_skipped
      end
      certify_reported(
        report,
        output_dir,
        "certificate_mro_precedence.lean",
        mro_certificate_text(level_labels)
      )
    end

    # --- Scenario (b): alias_method + reopen redefine ---------------------

    def run_alias_runtime
      klass = Class.new
      klass.class_eval do
        define_method(:target) { "old_impl" }
        alias_method :orig, :target
      end
      klass.class_eval do
        define_method(:target) { "new_impl" }
      end
      obj = klass.new
      orig_result = obj.orig
      target_result = obj.target
      {
        "orig_result" => orig_result,
        "target_result" => target_result,
        "preserved" => orig_result == "old_impl" && target_result == "new_impl" &&
          orig_result != target_result
      }
    end

    def eval_alias(input, output_dir, runtime)
      report = {"family" => "alias_and_reopen_monkeypatch"}
      if runtime
        obs = run_alias_runtime
        report["witness"] = obs
        report["observations"] = obs
        report["runtime"] = runtime_base
        unless obs["orig_result"] == "old_impl" && obs["target_result"] == "new_impl" &&
               obs["preserved"] == true
          return runtime_mismatch(report, obs, {
            "orig_result" => "old_impl",
            "target_result" => "new_impl",
            "preserved" => true
          })
        end
        old_impl = obs["orig_result"]
        new_impl = obs["target_result"]
      else
        old_impl = "old_impl"
        new_impl = "new_impl"
        report["witness"] = {
          "orig_result" => old_impl,
          "target_result" => new_impl,
          "preserved" => true
        }
        report["observations"] = report["witness"]
        report["runtime"] = runtime_skipped
      end
      certify_reported(
        report,
        output_dir,
        "certificate_alias_reopen.lean",
        alias_certificate_text(old_impl, new_impl)
      )
    end

    # --- Scenario (c): inline cache invalidation --------------------------

    def vm_stat_snapshot
      full = RubyVM.stat
      requested_supported = true
      requested_value = nil
      begin
        requested_value = RubyVM.stat(:global_constant_state)
      rescue ArgumentError
        requested_supported = false
      end
      fallback = begin
        RubyVM.stat(:constant_cache_invalidations)
      rescue StandardError
        nil
      end
      {
        "global_constant_state_requested_supported" => requested_supported,
        "global_constant_state" => requested_value,
        "constant_cache_invalidations" => fallback,
        "stat_keys" => full.keys.map(&:to_s).sort
      }
    end

    def run_inline_cache_runtime
      patches = []
      klass = Class.new
      klass.singleton_class.define_method(:method_added) do |name|
        patches << name if name == :cached_op
      end
      klass.define_method(:cached_op) { "old_impl" }
      obj = klass.new
      trace_events = []
      trace = TracePoint.new(:call) do |tp|
        if tp.method_id == :cached_op && tp.defined_class == klass
          trace_events << {"event" => tp.event.to_s, "method" => tp.method_id.to_s}
        end
      end
      before = nil
      trace.enable { before = obj.cached_op }
      patches_before = patches.dup
      stat_before = vm_stat_snapshot
      klass.define_method(:cached_op) { "new_impl" }
      patches_after = patches.dup
      stat_after = vm_stat_snapshot
      after = nil
      trace.enable { after = obj.cached_op }
      trace.disable
      {
        "before" => before,
        "after" => after,
        "patch_reflected" => before == "old_impl" && after == "new_impl" && before != after,
        "method_added_events" => patches_after.map(&:to_s),
        "method_added_delta" => patches_after.length - patches_before.length,
        "trace_events" => trace_events,
        "trace_event_count" => trace_events.length,
        "rubyvm_stat_before" => stat_before,
        "rubyvm_stat_after" => stat_after
      }
    end

    def eval_inline_cache(input, output_dir, runtime)
      report = {"family" => "inline_cache_invalidation_on_patch"}
      if runtime
        obs = run_inline_cache_runtime
        report["witness"] = obs
        report["observations"] = obs
        report["runtime"] = runtime_base
        matches = obs["before"] == "old_impl" &&
                  obs["after"] == "new_impl" &&
                  obs["patch_reflected"] == true &&
                  obs["method_added_delta"] == 1 &&
                  obs["method_added_events"] == %w[cached_op cached_op] &&
                  obs["trace_event_count"] == 2 &&
                  obs.dig("rubyvm_stat_before", "stat_keys").include?("constant_cache_invalidations") &&
                  obs.dig("rubyvm_stat_after", "stat_keys").include?("constant_cache_invalidations")
        unless matches
          return runtime_mismatch(report, obs, {
            "before" => "old_impl",
            "after" => "new_impl",
            "patch_reflected" => true,
            "method_added_delta" => 1,
            "trace_event_count" => 2
          })
        end
        old_impl = obs["before"]
        new_impl = obs["after"]
      else
        old_impl = "old_impl"
        new_impl = "new_impl"
        report["witness"] = {
          "before" => old_impl,
          "after" => new_impl,
          "patch_reflected" => true,
          "method_added_delta" => 1,
          "trace_event_count" => 2
        }
        report["observations"] = report["witness"]
        report["runtime"] = runtime_skipped
      end
      certify_reported(
        report,
        output_dir,
        "certificate_inline_cache.lean",
        inline_cache_certificate_text(old_impl, new_impl)
      )
    end

    # --- Scenario (d): Integer#+ BOP redefinition in a child process ------

    def run_bop_child_runtime
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "-rjson", "-e", BOP_CHILD_SCRIPT
      )
      unless status.success?
        return {
          "error" => "child_exit_status:#{status.exitstatus}",
          "stderr" => stderr.to_s[0, 500],
          "stdout" => stdout.to_s[0, 500]
        }
      end
      line = stdout.to_s.strip.split(/\r?\n/).last
      child = JSON.parse(line)
      child.merge(
        "child_exit_status" => status.exitstatus,
        "child_stderr_empty" => stderr.to_s.empty?,
        "parent_pid" => Process.pid,
        "child_pid" => child["process_id"],
        "parent_integer_plus_intact" => (2 + 3 == 5),
        "parent_plus_owner" => Integer.instance_method(:+).owner.to_s
      )
    rescue JSON::ParserError, SystemCallError => e
      {
        "error" => "child_parse_error:#{e.class}: #{e.message}"
      }
    end

    def eval_bop(input, output_dir, runtime)
      report = {"family" => "bop_integer_plus_redefinition_witness"}
      if runtime
        obs = run_bop_child_runtime
        report["witness"] = obs
        report["observations"] = obs
        report["runtime"] = runtime_base
        matches = obs["error"].nil? &&
                  obs["fast_path_before"] == 5 &&
                  obs["slow_path_patched"] == 105 &&
                  obs["diverges"] == true &&
                  obs["direct_alias_result"] == 5 &&
                  obs["secondary_patched"] == 130 &&
                  obs["plus_owner"] == "Integer" &&
                  obs["child_pid"] != Process.pid &&
                  obs["parent_integer_plus_intact"] == true &&
                  obs["parent_plus_owner"] == "Integer" &&
                  (2 + 3 == 5)
        unless matches
          return runtime_mismatch(report, obs, {
            "fast_path_before" => 5,
            "slow_path_patched" => 105,
            "diverges" => true,
            "direct_alias_result" => 5,
            "secondary_patched" => 130,
            "plus_owner" => "Integer",
            "parent_integer_plus_intact" => true
          })
        end
        fast_value = obs["fast_path_before"]
        slow_value = obs["slow_path_patched"]
      else
        fast_value = 5
        slow_value = 105
        report["witness"] = {
          "fast_path_before" => fast_value,
          "slow_path_patched" => slow_value,
          "diverges" => true,
          "parent_integer_plus_intact" => true
        }
        report["observations"] = report["witness"]
        report["runtime"] = runtime_skipped
      end
      certify_reported(
        report,
        output_dir,
        "certificate_bop_redefinition.lean",
        bop_certificate_text(fast_value, slow_value)
      )
    end

    # --- Scenario (e): external eval patch fail-closed --------------------

    def detect_external_boundaries(input, source)
      boundaries = []
      explicit = input["has_external_eval_patch"] == true ||
                 input["hasExternalEvalPatch"] == true
      boundaries << "unbounded_external_eval_patching:has_external_eval_patch" if explicit
      if source.to_s.match?(/\b(?:eval|class_eval|module_eval|instance_eval)\b/)
        boundaries << "unbounded_external_eval_patching:eval"
      end
      if source.to_s.match?(/\b(?:Kernel\s*\.\s*eval|Object\s*\.\s*send)\b/)
        boundaries << "unbounded_external_eval_patching:dynamic_send"
      end
      boundaries << "unbounded_external_eval_patching:external_eval_patch" if boundaries.empty?
      boundaries.uniq
    end

    def eval_external_eval(input, output_dir, runtime)
      source = input["source"].to_s
      boundaries = detect_external_boundaries(input, source)
      {
        "family" => "external_eval_patch_fail_closed",
        "status" => "unknown",
        "reason" => boundaries.first,
        "boundaries" => boundaries,
        "fail_closed" => true,
        "witness" => nil,
        "observations" => {
          "has_external_eval_patch" => boundaries.any? { |b| b.include?("has_external_eval_patch") || b.include?("eval") },
          "source_present" => !source.empty?,
          "source_sha256" => source.empty? ? nil : Digest::SHA256.hexdigest(source),
          "closed_world_static_result" => "unknown"
        },
        "runtime" => {
          "status" => "not_run",
          "engine" => "CRuby #{RUBY_VERSION}",
          "ruby" => RUBY_VERSION,
          "ruby_requirement" => RUBY_REQUIREMENT,
          "live_cruby" => false
        },
        "certificate" => nil
      }
    end

    # --- Lean certificate generation and verification ---------------------

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def lean_base
      File.read(File.join(repo_root, "Rails/DeepMonkeyPatch.lean"), encoding: "UTF-8")
    end

    def lean_string(value)
      str = value.to_s
      raise Unsupported, "unsupported_non_ascii_string" unless str.ascii_only?
      escaped = str.gsub("\\", "\\\\\\\\").gsub('"', '\\"')
      "\"#{escaped}\""
    end

    def theorem_lines(name, assertions)
      raise Unsupported, "empty_certificate_assertions" if assertions.empty?
      lines = ["theorem #{name} :"]
      assertions.each_with_index do |assertion, idx|
        suffix = idx == assertions.length - 1 ? " := by" : " /\\"
        lines << "    #{assertion}#{suffix}"
      end
      lines << "  decide"
      lines << ""
      lines
    end

    def certificate_preamble
      [lean_base.rstrip, "", "open DeepMonkeyPatch", ""]
    end

    def mro_certificate_text(levels = nil)
      labels = {
        "singleton" => "singleton_impl",
        "prepend" => "prepend_impl",
        "class" => "class_impl",
        "include" => "include_impl",
        "superclass" => "super_impl"
      }.merge(levels || {})
      s = lean_string(labels["singleton"])
      p = lean_string(labels["prepend"])
      o = lean_string(labels["class"])
      i = lean_string(labels["include"])
      sup = lean_string(labels["superclass"])
      lines = certificate_preamble
      lines << "def certSingletonTable : MethodTable := [(\"probe\", #{s})]"
      lines << "def certPrependTable : MethodTable := [(\"probe\", #{p})]"
      lines << "def certOwnTable : MethodTable := [(\"probe\", #{o})]"
      lines << "def certIncludeTable : MethodTable := [(\"probe\", #{i})]"
      lines << "def certSuperTable : MethodTable := [(\"probe\", #{sup})]"
      lines << ""
      lines << "def certMroAll : ClassModel := mkClass certSingletonTable [certPrependTable] certOwnTable [certIncludeTable] [certSuperTable]"
      lines << "def certMroPrepend : ClassModel := mkClass [] [certPrependTable] certOwnTable [certIncludeTable] [certSuperTable]"
      lines << "def certMroClass : ClassModel := mkClass [] [] certOwnTable [certIncludeTable] [certSuperTable]"
      lines << "def certMroInclude : ClassModel := mkClass [] [] [] [certIncludeTable] [certSuperTable]"
      lines << "def certMroSuper : ClassModel := mkClass [] [] [] [] [certSuperTable]"
      lines << ""
      assertions = [
        "lookupMethod certMroAll \"probe\" = some #{s}",
        "lookupMethod certMroPrepend \"probe\" = some #{p}",
        "lookupMethod certMroClass \"probe\" = some #{o}",
        "lookupMethod certMroInclude \"probe\" = some #{i}",
        "lookupMethod certMroSuper \"probe\" = some #{sup}"
      ]
      lines.concat(theorem_lines("certificate_mro_precedence", assertions))
      lines.join("\n") + "\n"
    end

    def alias_certificate_text(old_impl = "old_impl", new_impl = "new_impl")
      old_s = lean_string(old_impl)
      new_s = lean_string(new_impl)
      lines = certificate_preamble
      lines << "def certAliasInitial : MethodTable := [(\"target\", #{old_s})]"
      lines << "def certAliasOrig : MethodTable := certAliasInitial.alias \"orig\" \"target\""
      lines << "def certAliasReopened : MethodTable := certAliasOrig.define \"target\" #{new_s}"
      lines << ""
      assertions = [
        "certAliasReopened.lookup \"orig\" = some #{old_s}",
        "certAliasReopened.lookup \"target\" = some #{new_s}",
        "(certAliasReopened.lookup \"orig\" != certAliasReopened.lookup \"target\") = true"
      ]
      lines.concat(theorem_lines("certificate_alias_reopen", assertions))
      lines.join("\n") + "\n"
    end

    def inline_cache_certificate_text(old_impl = "old_impl", new_impl = "new_impl")
      old_s = lean_string(old_impl)
      new_s = lean_string(new_impl)
      lines = certificate_preamble
      lines << "def certWorldBefore : World := defineMethod initialWorld \"cached_op\" #{old_s}"
      lines << "def certCacheBefore : InlineCacheEntry := refreshCache certWorldBefore \"cached_op\""
      lines << "def certWorldAfter : World := defineMethod certWorldBefore \"cached_op\" #{new_s}"
      lines << ""
      assertions = [
        "certWorldBefore.methodState = 1",
        "certCacheBefore.version = certWorldBefore.methodState",
        "certCacheBefore.cachedImpl = some #{old_s}",
        "certWorldAfter.methodState = certWorldBefore.methodState + 1",
        "Not (certCacheBefore.version = certWorldAfter.methodState)",
        "lookupWithCache certWorldAfter certCacheBefore \"cached_op\" = some #{new_s}",
        "lookupMethod certWorldAfter.cls \"cached_op\" = some #{new_s}"
      ]
      lines.concat(theorem_lines("certificate_inline_cache_invalidation", assertions))
      lines.join("\n") + "\n"
    end

    def bop_certificate_text(fast_value = 5, slow_value = 105, a = 2, b = 3)
      fast = Integer(fast_value)
      slow = Integer(slow_value)
      left = Integer(a)
      right = Integer(b)
      delta = slow - fast
      lines = certificate_preamble
      lines << "def certBopWorld : World := patchIntegerPlus initialWorld (.offset #{delta})"
      lines << ""
      assertions = [
        "certBopWorld.integerPlusBopIntact = false",
        "certBopWorld.methodState = 1",
        "optPlusFastPath #{left} #{right} = #{fast}",
        "optPlusSlowPath certBopWorld #{left} #{right} = #{slow}",
        "optPlus certBopWorld #{left} #{right} = #{slow}",
        "(optPlusFastPath #{left} #{right} != optPlusSlowPath certBopWorld #{left} #{right}) = true"
      ]
      lines.concat(theorem_lines("certificate_bop_redefinition_witness", assertions))
      lines.join("\n") + "\n"
    end

    def external_eval_model_certificate_text
      lines = certificate_preamble
      lines << "def certExternalPatchSource : PatchSource :="
      lines << "  { hasExternalEvalPatch := true, hasDynamicSend := false, hasOpenWorld := false }"
      lines << ""
      assertions = [
        "analyzePatchSource certExternalPatchSource = AnalysisResult.unknown",
        "(analyzePatchSource certExternalPatchSource != AnalysisResult.checked) = true"
      ]
      lines.concat(theorem_lines("certificate_external_eval_fail_closed", assertions))
      lines.join("\n") + "\n"
    end

    def verify_certificate(dir, filename, text)
      FileUtils.mkdir_p(dir)
      if text.to_s.match?(FORBIDDEN_LEAN_PATTERN)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "forbidden_lean_token"
        }
      end
      unless text.to_s.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "non_ascii_certificate"
        }
      end
      result = GenAudit.verify(dir, filename, text)
      if result["status"] == "proved" && text.to_s.match?(/\b(?:sorry|admit)\b/)
        return result.merge("status" => "unknown", "reason" => "forbidden_proof_token")
      end
      if result["status"] == "proved" && text.to_s.match?(/^\s*axiom\b/)
        return result.merge("status" => "unknown", "reason" => "unapproved_axiom")
      end
      result
    rescue StandardError => e
      {"file" => filename, "status" => "unknown", "reason" => "verify_error:#{e.class}: #{e.message}"}
    end

    def certify_reported(report, output_dir, filename, text)
      result = if output_dir.nil?
                 Dir.mktmpdir { |tmp| verify_certificate(tmp, filename, text) }
               else
                 verify_certificate(output_dir, filename, text)
               end
      report["certificate"] = result
      if result["status"] == "proved"
        report["status"] = "checked"
        report["reason"] = "verified"
      else
        report["status"] = "unknown"
        report["reason"] = "certificate_failed:#{result['status']}"
      end
      report
    end
  end
end
