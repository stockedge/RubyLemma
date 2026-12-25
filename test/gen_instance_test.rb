require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenInstanceTest < Minitest::Test
  def test_declared_receiver_state_and_keyword_projection
    Dir.mktmpdir do |dir|
      path = File.join(dir,"wallet_spec.rb")
      src = <<~SPEC
        class Wallet
          attr_reader :balance
          def initialize(n) = @balance = n
          def enough?(amount:) = amount <= balance
        end
        RSpec.describe Wallet do
          let(:wallet) { Wallet.new(20) }
          it { expect(wallet.enough?(amount: 12)).to eq(true) }
          it { expect(wallet.enough?(amount: 30)).to eq(false) }
        end
      SPEC
      File.binwrite(path,src)
      app = RailsFormal::GenApp
      scan = app.analyze(dir, {}, nil, runtime: true)
      assert_empty scan["groups"]
      refute_empty scan["issues"]
      File.open(path,"ab") { |f| f.write(<<~SPEC) }
        RailsFormal::GenMatcherAdapter.inputs(Wallet, :enough?, name: "balance_amount") do |receiver, parameters|
          [receiver.balance, parameters.fetch(:amount)]
        end
      SPEC
      args = %w[x1 x0].map { |n| {"op"=>"var","name"=>n} }
      rules = {"Wallet#enough?@balance_amount"=>{"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"le","args"=>args}}}
      r = app.analyze(dir, rules, nil, runtime: true)
      assert_equal "proved", r["status"], r["issues"].inspect
      assert_equal [[20,12],[20,30]], r["groups"].first["expectations"].map { |a| a["input"] }.sort
      assert_equal "unknown", r["runtime_binding_proof"]
    end
  end
  def test_project_string_input_without_sending_string_to_prover
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "length_spec.rb"), <<~SPEC)
        class TextRule
          def self.length(text) = text.length
        end
        RailsFormal::GenMatcherAdapter.inputs(TextRule, :length, singleton: true, name: "length") do |_, args|
          [args.fetch(:text).length]
        end
        RSpec.describe TextRule do
          it { expect(TextRule.length("abc")).to eq(3) }
        end
      SPEC
      rules = {"TextRule.length@length"=>{"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"var","name"=>"x"}}}
      report = RailsFormal::GenApp.analyze(dir, rules, nil, runtime: true)
      assert_equal "proved", report["status"], report["issues"].inspect
      assert_equal [3], report.dig("groups",0,"expectations",0,"input")
      assert_equal "declared", report.dig("groups",0,"expectations",0,"input_projection")
    end
  end
end
