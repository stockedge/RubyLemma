# frozen_string_literal: true

# Raw observation probe for the neutral RF36 policy fixture. It executes the
# independent case list against a target implementation and prints normalized
# observations only; comparison against independent expectations is done by the
# caller. It never reports a pass/fail verdict.
# Usage: ruby policy_probe.rb TARGET_RB EXPECTATION_JSON
require "digest"
require "json"

target_path = File.expand_path(ARGV.fetch(0))
expectation_path = File.expand_path(ARGV.fetch(1))
require target_path
expectation = JSON.parse(File.read(expectation_path, encoding: "utf-8")).fetch("expectation")

def normalize_value(value)
  case value
  when Hash
    value.to_h { |key, item| [key.to_s, normalize_value(item)] }
  when Array
    value.map { |item| normalize_value(item) }
  else
    value
  end
end

policy_cases = expectation.fetch("policy_cases")
cases = policy_cases.to_h do |id, row|
  call = row.fetch("call").transform_keys(&:to_sym)
  observed = begin
    { "allowed" => normalize_value(Rf36NeutralPolicy.approve?(**call)) }
  rescue StandardError => error
    { "error_class" => error.class.name }
  end
  [id, observed]
end

effect_expectations = expectation.fetch("effects")
effects = effect_expectations.keys.to_h do |state|
  approved = state == "approved"
  observed = begin
    Rf36NeutralPolicy.effects_for(approved: approved)
  rescue StandardError => error
    { "error_class" => error.class.name }
  end
  [state, normalize_value(observed)]
end

converter = expectation.fetch("converter")
input = converter.fetch("input")
converted = begin
  normalize_value(Rf36NeutralPolicy.convert(input.fetch("actor_id"), input.fetch("request_id")))
rescue StandardError => error
  { "error_class" => error.class.name }
end

puts JSON.generate(
  "schema_version" => 1,
  "kind" => "rf36_neutral_policy_probe",
  "status" => "ok",
  "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
  "value" => {
    "policy_cases" => cases,
    "effects" => effects,
    "converter" => converted
  },
  "type" => "Hash",
  "witness" => {
    "case_count" => cases.length,
    "case_ids" => cases.keys,
    "effect_states" => effects.keys,
    "converter_input" => normalize_value(input)
  }
)
