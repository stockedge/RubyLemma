require "minitest/autorun"
require_relative "../lib/rails_formal/gen01"
require_relative "../lib/rails_formal/gen02"
require_relative "../lib/rails_formal/gen03"

class Gen03PipelineTest < Minitest::Test
  def test_validation_against_real_group
    source = "RSpec.describe X do; it { expect(X.f(71)).to eq(7) }; end"
    group = RailsFormal::Gen02.group(RailsFormal::Gen01.extract(source: source, path: "rate.rb"))["groups"].fetch(0)
    candidate = group.slice("target", "input_type", "output_type").merge(
      "id" => "rate", "evidence_ids" => group["expectations"].map { |e| e["id"] },
      "pre" => { "op" => "const", "value" => true },
      "body" => { "op" => "div", "args" => [{ "op" => "var", "name" => "x" }, { "op" => "const", "value" => 10 }] })
    accepted = RailsFormal::Gen03.validate(group, candidate)
    public_request = RailsFormal::Gen03.provider_content(group)
    refute_includes JSON.generate(public_request), "rate.rb"
    refute_includes JSON.generate(public_request), "X.f"
    assert_match(/\A[0-9a-f]{64}\z/, accepted.fetch("payload_sha256"))
    [{ "evidence_ids" => ["forged"] }, { "body" => { "op" => "eval" } },
     { "body" => { "op" => "var", "name" => "y" } }].each do |mutation|
      assert_raises(ArgumentError) { RailsFormal::Gen03.validate(group, candidate.merge(mutation)) }
    end
  end
end
