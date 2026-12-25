# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require_relative "../lib/rails_formal/ml50"

module ML50TestHelper
  ROOT = File.expand_path("..", __dir__)
  FIXTURES = File.join(ROOT, "test/fixtures/ml50")

  def root
    ROOT
  end

  def deep_dup(value)
    Marshal.load(Marshal.dump(value))
  end

  def load_fixture(name)
    JSON.parse(File.read(File.join(FIXTURES, name), encoding: "utf-8"))
  end

  def snapshot
    @snapshot ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/ml50/snapshot.json"), encoding: "utf-8"))
  end

  def capabilities
    @capabilities ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/ml50/capabilities.json"), encoding: "utf-8"))
  end

  def observations
    @observations ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/ml50/toolchain_observations.json"), encoding: "utf-8"))
  end

  def december
    @december ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/ml50/observations/tiobe-2026-12.json"), encoding: "utf-8"))
  end

  def mutations
    @mutations ||= load_fixture("snapshot_mutations.json")
  end

  def capability_mutations
    @capability_mutations ||= load_fixture("capability_mutations.json")
  end

  def fetch_node(document, path)
    path.reduce(document) do |node, key|
      node.is_a?(Array) ? node.fetch(key) : node.fetch(key)
    end
  end

  def apply_mutations(document, changes)
    result = deep_dup(document)
    changes.each do |change|
      path = change.fetch("path")
      case change.fetch("op")
      when "set"
        parent = fetch_node(result, path[0...-1])
        parent[path.last] = deep_dup(change["value"])
      when "append"
        fetch_node(result, path) << deep_dup(change.fetch("value"))
      when "delete"
        parent = fetch_node(result, path[0...-1])
        key = path.last
        parent.is_a?(Array) ? parent.delete_at(key) : parent.delete(key)
      else
        raise "unknown mutation op #{change.fetch('op')}"
      end
    end
    result
  end

  def snapshot_with(name)
    apply_mutations(snapshot, mutations.fetch(name))
  end

  def december_with(name)
    apply_mutations(december, mutations.fetch(name))
  end

  def capability_bundle(name)
    fixture = capability_mutations.fetch(name)
    document = deep_dup(capabilities)
    document.fetch("claims") << fixture.fetch("claim")
    evidence = fixture["evidence"]
    document.fetch("evidence").concat(evidence.is_a?(Array) ? evidence : [evidence]) if evidence
    document
  end

  def assert_invalid(message = nil)
    error = assert_raises(RailsFormal::ML50::InvalidCatalog) { yield }
    assert_includes error.message, message if message
    error
  end
end
