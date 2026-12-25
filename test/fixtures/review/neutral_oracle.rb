# frozen_string_literal: true

# A real implementation oracle for the neutral fixture. It is a separate
# process from the expectation spec and from the other oracles.
#   ruby neutral_oracle.rb cap|converter|effects [target.rb]
require "digest"
require "json"

target = File.expand_path(ARGV[1] || File.join(__dir__, "neutral_leave.rb"), Dir.pwd)
target_path = target.end_with?(".rb") ? target : "#{target}.rb"
require target_path

check = ARGV[0] || "cap"
case check
when "cap"
  checks = {
    "owner_allowed" => NeutralLeave.authorized?(7, 7),
    "other_denied" => !NeutralLeave.authorized?(8, 7),
    "exact_fit_accepted" => NeutralLeave.settle(total: 10, used: 4, requested: 6) == { accepted: true, used: 10, status: 200 },
    "over_cap_rejected" => NeutralLeave.settle(total: 10, used: 4, requested: 7) == { accepted: false, used: 4, status: 422 },
    "approval_requires_submit" => NeutralLeave.transition({ "submitted" => true }, { "type" => "approve" })["approved"] == true &&
      NeutralLeave.transition({ "submitted" => false }, { "type" => "approve" })["approved"].nil?,
    "commit_after_update" => NeutralLeave.effects_for(true).last == "transaction_commit",
    "converter_positions" => NeutralLeave.convert(7, 11) == { actor: 7, request: 11 }
  }
  value = checks.values.all?
  puts JSON.generate("status" => "ok", "value" => value, "type" => "TrueClass",
                     "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
                     "checked" => checks)
when "converter"
  value = NeutralLeave.convert(7, 11)
  puts JSON.generate("status" => "ok", "value" => value.transform_keys(&:to_s), "type" => "Hash",
                     "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
                     "checked" => { "converter" => value })
when "converter_roundtrip"
  value = NeutralLeave.convert(7, 11)
  roundtrip = value.key?(:actor) && value.key?(:request) &&
              value[:actor] == 7 && value[:request] == 11
  puts JSON.generate("status" => "ok", "value" => value.transform_keys(&:to_s), "type" => "Hash",
                     "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
                     "checked" => { "roundtrip" => roundtrip })
when "effects"
  effects = NeutralLeave.effects_for(true)
  puts JSON.generate("status" => "ok", "value" => effects, "effects" => effects, "type" => "Array",
                     "target_sha256" => Digest::SHA256.file(target_path).hexdigest,
                     "checked" => { "effects" => effects })
else
  puts JSON.generate("status" => "unsupported", "reason" => "unknown check #{check}")
  exit 2
end
