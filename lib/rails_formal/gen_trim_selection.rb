# frozen_string_literal: true

module RailsFormal::GenTrimSelection
  module_function

  def compare(site, event)
    unknown = ->(reason) { { "status" => "unknown", "reason" => reason } }

    frame = event["guard_frame"]
    return unknown.call("guard_frame must be a Hash") unless frame.is_a?(Hash)

    tests = frame["tests"]
    return unknown.call("missing_tests") unless Hash === tests
    expected_keys = site.fetch("candidate_guards").flatten.flat_map(&:keys).uniq
    return unknown.call("guard_frame keys do not match candidate guards") unless tests.size == expected_keys.size && expected_keys.all? { |key| tests.key?(key) }
    return unknown.call("guard_frame values must be booleans") unless tests.values.all? { |value| value == true || value == false }

    candidates = site.fetch("candidates")
    guards = site.fetch("candidate_guards")
    selected = candidates.each_with_index.select do |_candidate, index|
      guards.fetch(index).any? do |conjunction|
        conjunction.all? { |key, value| tests.fetch(key) == value }
      end
    end.map(&:first)

    expected = event.fetch("trim_observation").fetch("candidate_unit")
    return unknown.call("candidate guards did not select exactly the observed candidate") unless selected == [expected]

    source = certificate(site, tests, expected)
    return unknown.call("invalid_candidates") unless source
    proof = yield source if block_given?
    result = {
      "status" => "unknown",
      "guard_comparison" => "matched",
      "proof" => proof,
      "candidate_unit" => expected,
      "decode_sha256" => event.fetch("trim_caller").fetch("decode_sha256")
    }
    if frame["changed_dispatch"]
      result["reason"] = "changed_dispatch"
    elsif frame["eval_entry"] != "eval"
      result["reason"] = "missing_dispatch"
    elsif proof && proof["status"] == "proved"
      result["status"] = "observed"
    else
      result["reason"] = "unproved_selection"
    end
    result
  end

  def certificate(site, tests, expected)
    return unless (site.fetch("candidates") + [expected]).all? { |id| Integer === id && id >= 0 }
    keys = tests.keys.sort
    key_indices = keys.each_with_index.to_h

    serialize_guard = lambda do |guard|
      pairs = guard.map do |key, value|
        "(#{key_indices.fetch(key)}, #{value ? 'true' : 'false'})"
      end
      "([#{pairs.join(', ')}] : List (Nat × Bool))"
    end

    groups = site.fetch("candidate_guards").each_with_index.map do |or_groups, candidate_id|
      serialized_groups = or_groups.map { |guard| serialize_guard.call(guard) }
      "(#{site.fetch("candidates").fetch(candidate_id)}, [#{serialized_groups.join(', ')}])"
    end

    test_values = keys.map { |key| tests.fetch(key) ? "true" : "false" }

    <<~LEAN
      def trimTests : List Bool := [#{test_values.join(', ')}]
      def trimGroups : List (Nat × List (List (Nat × Bool))) := [#{groups.join(', ')}]
      theorem trimSelected : (trimGroups.filter (fun row => row.2.any (fun g => g.all (fun p => trimTests[p.1]? == some p.2)))).map Prod.fst = [#{expected}] := by decide
    LEAN
  end
end
