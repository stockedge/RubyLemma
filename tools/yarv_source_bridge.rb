# frozen_string_literal: true
require_relative "../lib/rails_formal/yarv_source_bridge"

constructor_outcomes = ARGV.first == '--constructor-outcomes'
ARGV.shift if constructor_outcomes
feature = /\A--(infer|generalize)-(relations|preservation|transactions)\z/.match(ARGV.first.to_s)
transactions = feature&.[](2) == "transactions"
preservation = transactions || feature&.[](2) == "preservation"
relations = !feature.nil?
ARGV[0] = "--#{feature[1]}-db" if feature
mode = ARGV.shift if %w[--outcomes --eval-state --eval-caller --eval-bytecode --eval-selection --eval-semantics --eval-candidates --observe-indexes --observe-memory --observe-locks --infer-db --generalize-db --observe-db --observe --infer-observed --generalize-observed --coverage --matcher --matcher-outcomes --spec --infer --generalize].include?(ARGV.first)
abort "usage: ruby tools/yarv_source_bridge.rb [--constructor-outcomes] ([--outcomes] EXPRESSION.json | --eval-state ROOT | --eval-caller ROOT | --eval-bytecode ROOT | --eval-selection ROOT | --eval-semantics ROOT | --eval-candidates ROOT | --coverage ROOT | --observe TRUSTED_ROOT | --infer-observed TRUSTED_ROOT | --generalize-observed TRUSTED_ROOT CANDIDATES.json | --observe-indexes TRUSTED_ROOT | --observe-memory TRUSTED_ROOT | --observe-locks TRUSTED_ROOT | --infer-transactions TRUSTED_ROOT TARGETS.json | --generalize-transactions TRUSTED_ROOT TARGETS.json CANDIDATES.json | --infer-preservation TRUSTED_ROOT TARGETS.json | --generalize-preservation TRUSTED_ROOT TARGETS.json CANDIDATES.json | --infer-relations TRUSTED_ROOT TARGETS.json | --generalize-relations TRUSTED_ROOT TARGETS.json CANDIDATES.json | --infer-db TRUSTED_ROOT TARGETS.json | --generalize-db TRUSTED_ROOT TARGETS.json CANDIDATES.json | --observe-db TRUSTED_ROOT TARGETS.json | --matcher DECLARATION.rb | --matcher-outcomes DECLARATION.rb | --spec SPEC_OR_ROOT | --infer SPEC_OR_ROOT | --generalize SPEC_OR_ROOT CANDIDATES.json) NEW_OUTPUT_DIR" unless (!constructor_outcomes || %w[--spec --infer --generalize].include?(mode)) && ARGV.size == (mode == '--generalize-db' ? 4 : %w[--infer-db --generalize --generalize-observed --observe-db].include?(mode) ? 3 : 2)
begin
  observing = %w[--observe-indexes --observe-memory --observe --observe-db --observe-locks].include?(mode)
  if %w[--eval-state --eval-caller --eval-bytecode --eval-selection --eval-semantics].include?(mode)
    require_relative "../lib/rails_formal/yarv_eval_semantics"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvEvalSemantics.analyze(root:File.realpath(ARGV.first),dir:ARGV.last,selection:mode == "--eval-selection",bytecode:mode == "--eval-bytecode",caller_check:mode == "--eval-caller",state_check:mode == "--eval-state")
  elsif mode == "--eval-candidates"
    require_relative "../lib/rails_formal/yarv_eval_candidates"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvEvalCandidates.analyze(root:File.realpath(ARGV.first),dir:ARGV.last)
  elsif %w[--observe-memory --observe-indexes].include?(mode)
    require_relative "../lib/rails_formal/yarv_memory"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvMemory.analyze(root:ARGV.first,dir:ARGV.last,dynamic:mode == "--observe-indexes")
  elsif mode == "--observe-locks"
    require_relative "../lib/rails_formal/yarv_locks"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvLocks.analyze(root:ARGV.first,dir:ARGV.last)
  elsif %w[--infer-db --generalize-db --infer-observed --generalize-observed].include?(mode)
    require_relative "../lib/rails_formal/yarv_observed_laws"
    if %w[--infer-db --generalize-db].include?(mode)
      mapping = JSON.parse(File.binread(ARGV[1]))
      raise ArgumentError unless Hash === mapping
    end
    if %w[--generalize-observed --generalize-db].include?(mode)
      candidates = JSON.parse(File.binread(ARGV[-2]))
      raise ArgumentError unless Hash === candidates
    end
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvObservedLaws.new.analyze(root:ARGV.first,dir:ARGV.last,candidates:candidates,mapping:mapping,relations:relations,preservation:preservation,transactions:transactions)
  elsif observing
    if mode == "--observe-db"
      mapping = JSON.parse(File.binread(ARGV[1]))
      raise ArgumentError unless Hash === mapping
    end
    require_relative "../lib/rails_formal/yarv_observation"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvObservation.analyze(root:ARGV.first,dir:ARGV.last,mapping:mapping)
  elsif mode == "--coverage"
    require_relative "../lib/rails_formal/yarv_coverage"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvCoverage.analyze(root:ARGV.first,dir:ARGV.last)
  elsif %w[--spec --infer --generalize].include?(mode) && File.directory?(ARGV.first)
    require_relative "../lib/rails_formal/yarv_spec_project"
    input = RailsFormal::YarvSpecProject.new(ARGV.first)
  else
    input = File.binread(ARGV.first)
  end
  if mode == "--infer"
    require_relative "../lib/rails_formal/yarv_inference"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvInference.new.analyze(source:input,dir:ARGV.last,constructor_outcomes:constructor_outcomes)
  elsif %w[--spec --generalize].include?(mode)
    if mode == "--generalize"
      candidates = JSON.parse(File.binread(ARGV[1]))
      raise ArgumentError unless Hash === candidates
    end
    require_relative "../lib/rails_formal/yarv_spec_bridge"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvSpecBridge.analyze(source:input,dir:ARGV.last,candidates:candidates,constructor_outcomes:constructor_outcomes)
  elsif %w[--matcher --matcher-outcomes].include?(mode)
    require_relative "../lib/rails_formal/yarv_matcher_bridge"
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvMatcherBridge.analyze(source:input,dir:ARGV.last,outcomes:mode == "--matcher-outcomes")
  elsif !mode || mode == "--outcomes"
    spec = JSON.parse(input)
    raise ArgumentError unless Hash === spec && spec.keys.sort == %w[body params]
    Dir.mkdir(ARGV.last)
    result = RailsFormal::YarvSourceBridge.analyze(params:spec["params"],body:spec["body"],dir:ARGV.last,outcomes:mode == "--outcomes")
  end
  File.binwrite(File.join(ARGV.last,"report.json"),JSON.pretty_generate(result))
  puts JSON.generate(result)
  exit(result["status"] == (observing ? "observed" : "proved") ? 0 : 1)
rescue ArgumentError, JSON::ParserError, SystemCallError => e
  warn JSON.generate(status:"unknown",reason:e.message)
  exit 1
end
