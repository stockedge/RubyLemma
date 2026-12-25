# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/transition_rules"

class TransitionDifferentialTest < Minitest::Test
  class Gate
    attr_reader :open

    def initialize(open)
      @open = open
    end

    def apply(command)
      case command
      when "enter"
        result = @open
        @open = false
        result
      when "unlock"
        @open = true
      else
        raise ArgumentError
      end
    end
  end

  def test_lean_execution_agrees_with_cruby_on_sequences_and_first_missing_command
    rules = RailsFormal::TransitionRules
    # The expected transition relation is independent of Gate#apply.
    table = [[false, "enter", false, false], [true, "enter", true, false],
             [false, "unlock", true, true], [true, "unlock", true, true]]
    rows = table.map.with_index do |(before, command, returned, after), i|
      { "receiver_state" => true, "polarity" => "to", "operator" => "==",
        "input" => [{ "@open" => before }, command], "evidence_id" => i.to_s,
        "output" => { "return_value" => returned, "next_state" => { "@open" => after } } }
    end
    artifact = rules.synthesize(rows, "transition", { "class" => "Gate", "method" => "apply" })
    source = rules.lean_source(artifact)
    count = 0
    [true, false].each do |start|
      (0..4).each do |length|
        %w[enter unlock].repeated_permutation(length) do |commands|
          gate = Gate.new(start)
          returns = commands.map { |command| gate.apply(command) }
          initial = rules.state_literal("@open" => start)
          final = rules.state_literal("@open" => gate.open)
          values = returns.map { |v| rules.literal(v) }.join(", ")
          args = commands.map { |command| rules.literal([command]) }
          source << "example : run (step transitions) #{initial} [#{args.join(', ')}] = some ([#{values}], #{final}) := by decide\n"
          args << rules.literal(["missing"])
          source << "example : run (step transitions) #{initial} [#{args.join(', ')}] = none := by decide\n"
          count += 1
        end
      end
    end
    assert_equal 62, count
    out, status = Open3.capture2e("lean", "--stdin", stdin_data: source)
    assert status.success?, out.lines.first(12).join
  end
end
