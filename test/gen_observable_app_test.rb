require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenObservableAppTest < Minitest::Test
  def test_mixed_observables_are_distinct
    Dir.mktmpdir do |d|
      path = File.join(d, "ops_spec.rb")
      File.binwrite(path, <<~SPEC)
        RSpec.describe Cart do
          it { expect { Cart.add(2) }.to change(Item, :count).by(2) }
          it { expect { Cart.pay(-1) }.to raise_error(ArgumentError) }
          it { expect(Cart.add(3)).to eq(3) }
        end
      SPEC
      app = RailsFormal::GenApp
      scan = app.analyze(d, {}, nil)
      assert_equal 3, scan["groups"].size
      rules = scan["groups"].to_h do |g|
        x = {"op"=>"var", "name"=>"x"}
        pre = {"op"=>"const", "value"=>true}
        body = g["output"] == "Bool" ? {"op"=>"lt", "args"=>[x, {"op"=>"const", "value"=>0}]} : x
        [g["id"], {"pre"=>pre, "body"=>body}]
      end
      report = app.analyze(d, rules, nil)
      assert_equal "proved", report["status"], report["issues"].inspect
      assert_equal 3, report.dig("counts","proved_assertions")
      File.open(path, "ab") { |f| f.puts "RSpec.describe Cart do; it { expect { Cart.add(3) }.to change { Item.count }.by_at_least(1) }; end" }
      partial = app.analyze(d, rules, nil)
      assert_equal "partial", partial["status"]
      refute_empty partial["issues"]
    end
  end
end
