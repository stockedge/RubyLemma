# Neutral training examples only. The model supplied pre and body, not source IDs.
require_relative "../lib/rails_formal/gen01"
require_relative "../lib/rails_formal/gen02"
require_relative "../lib/rails_formal/gen03"

module Gen03Fee
  def self.inputs
    path = File.join(__dir__, "fixtures/gen03/fee_spec.rb")
    evidence = RailsFormal::Gen01.extract(source: File.binread(path), path: "fee_spec.rb")
    group = RailsFormal::Gen02.group(evidence).fetch("groups").fetch(0)
    ast = JSON.parse(File.read(File.join(__dir__, "fixtures/gen03/deepseek_fee.json")))
    response = group.slice("target", "input_type", "output_type").merge(ast).merge(
      "id" => "deepseek-fee", "evidence_ids" => group.fetch("expectations").map { |r| r.fetch("id") })
    [group, RailsFormal::Gen03.propose(group, recorded_json: JSON.generate(response))]
  end
end
