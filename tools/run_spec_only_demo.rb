# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/understanding_debt_eval"
require_relative "../lib/rails_formal/g4_release_readiness"

repo_root = File.expand_path("..", __dir__)
demo = RailsFormal::UnderstandingDebtEval.run_end_to_end_demo(repo_root: repo_root)
eval50 = RailsFormal::UnderstandingDebtEval.evaluate_50_questions

demo_path = File.join(repo_root, "rails_formal", "evidence", "work8_end_to_end_demo.json")
eval_path = File.join(repo_root, "rails_formal", "evidence", "work8_understanding_50q_report.json")
transcript_path = File.join(repo_root, "rails_formal", "evidence", "g4_offline_demo_transcript.json")
output_lines = RailsFormal::G4ReleaseReadiness.demo_stdout_lines(demo, eval50)
transcript = RailsFormal::G4ReleaseReadiness.build_offline_demo_transcript(
  demo: demo, evaluation: eval50, stdout_lines: output_lines, env: ENV
)
File.write(demo_path, JSON.pretty_generate(demo) + "\n", encoding: "utf-8")
File.write(eval_path, JSON.pretty_generate(eval50) + "\n", encoding: "utf-8")
File.write(transcript_path, JSON.pretty_generate(transcript) + "\n", encoding: "utf-8")

output_lines.each { |line| puts line }
