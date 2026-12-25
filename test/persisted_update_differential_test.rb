# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/transition_rules"

class PersistedUpdateDifferentialTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def cells(values)
    entries = values.sort.map do |key, value|
      "(#{RailsFormal::PredicateRules.literal(key)}, #{RailsFormal::TransitionRules.literal(value)})"
    end
    "[#{entries.join(", ")}]"
  end

  def test_update_relation_against_independent_cruby_oracle
    random = Random.new(2_708_499)
    source = File.read(File.join(ROOT, "Rails/PersistedUpdate.lean")) + "\nopen Rails.PersistedUpdate\n"
    alphabet = [nil, false, true, 0, -12, 99, "0", "x", "状態", "quote\"\n"]
    cases = 0
    24.times do
      before = %w[amount code locked].to_h { |name| [name, alphabet.sample(random: random)] }
      changes = before.keys.sample(random.rand(1..3), random: random).to_h { |name| [name, alphabet.sample(random: random)] }
      [false, true].each do |predicted|
        persisted = before.dup
        changes.each { |name, value| persisted[name] = value } if predicted
        variants = [
          [persisted, before, predicted, 1, true],
          [persisted.merge("code" => "mutated"), before, predicted, 1, false],
          [persisted, before.merge("locked" => "different"), predicted, 1, false],
          [persisted, before, !predicted, 1, false],
          [persisted, before, predicted, 2, false]
        ]
        variants.each do |after, restored, saved, count, expected|
          args = [before, changes, after, restored].map { |row| cells(row) }.join(" ")
          source << "example : agrees #{args} #{predicted} #{saved} 1 #{count} = #{expected} := by decide\n"
          cases += 1
        end
      end
    end
    assert_equal 240, cases
    out, status = Open3.capture2e("lean", "--stdin", stdin_data: source, chdir: ROOT)
    assert status.success?, out.lines.first(12).join
  end
end
