require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenExtensionAppTest < Minitest::Test
  def run_case(body, runtime: false, rules: nil)
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"ledger.rb"), <<~SPEC)
        class Sink
          def self.send_it(n) = n
          def self.post(n) = n
        end
        class Ledger
          def self.size = @size || 0
          def self.post(n)
            Sink.post(n)
            @size = size + n
            n.times { Sink.send_it(3) }
            n
          end
        end
      SPEC
      File.binwrite(File.join(dir,"logic_spec.rb"), <<~SPEC)
        require_relative "ledger"
        RSpec.describe Ledger do
          #{body}
        end
      SPEC
      app = RailsFormal::GenApp
      unless rules
        groups = app.analyze(dir, {}, nil, runtime: runtime)["groups"]
        rules = groups.to_h { |g| [g["id"], identity] }
      end
      app.analyze(dir, rules, nil, runtime: runtime)
    end
  end

  def identity
    {"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"var","name"=>"x"}}
  end

  def test_nested_assignment_predicates
    body = <<~SPEC
      it { expect(Ledger.post(4)).to satisfy { |v| a,(b,c) = v,[3,1]; a-b == c } }
      it { expect(Ledger.post(5)).not_to satisfy { |v| a,(b,c) = v,[3,1]; a-b == c } }
    SPEC
    [false,true].each do |runtime|
      report = run_case(body, runtime: runtime, rules: {"Ledger.post"=>identity})
      assert_equal "proved", report["status"], report["issues"].inspect
      assert_equal 2, report.dig("counts","proved_assertions")
      refute_equal "proved", run_case(body.sub("[3,1]", "[3,2]"), runtime: runtime,
                                     rules: {"Ledger.post"=>identity})["status"]
    end
  end

  def test_satisfy_implicit_it
    skip "requires Ruby 3.4+" if (RUBY_VERSION.split(".").first(2).map(&:to_i) <=> [3,4]) < 0
    body = <<~SPEC
      it { expect(Ledger.post(4)).to satisfy { n = it - 1; next n == 3 } }
      it { expect(Ledger.post(5)).not_to satisfy { it.even? } }
    SPEC
    [false,true].each do |runtime|
      report = run_case(body, runtime: runtime, rules: {"Ledger.post"=>identity})
      assert_equal "proved", report["status"], report["issues"].inspect
      assert_equal 2, report.dig("counts","proved_assertions")
      refute_equal "proved", run_case(body.sub("== 3", "== 4"), runtime: runtime,
                                     rules: {"Ledger.post"=>identity})["status"]
    end
  end

  def test_satisfy_is_a_constraint_on_the_output
    body = <<~SPEC
      it { expect(Ledger.post(4)).to satisfy { |v| v.even? && v >= 2 } }
      it { expect(Ledger.post(5)).not_to satisfy { |v| v < 3 || v > 7 } }
      it { expect(Ledger.post(3)).to eq(3) }
    SPEC
    [false,true].each do |runtime|
      r = run_case(body, runtime: runtime, rules: {"Ledger.post"=>identity})
      assert_equal "proved", r["status"], r["issues"].inspect
      assert_equal 3, r.dig("counts","proved_assertions")
      assert_includes r.dig("groups",0,"lean_source"), "Int.fdiv"
    end
    refute_equal "proved", run_case(body.sub("even?", "odd?"))["status"]
    refute_equal "proved", run_case(body.sub("v.even?", "Kernel.rand(2) == 1"))["status"]
  end

  def test_change_and_exception_are_distinct
    body = <<~SPEC
      it { expect { Ledger.post(2) }.to change { Ledger.size }.by_at_least(1) }
      it { expect { Ledger.post(3) }.to change { Ledger.size }.by_at_most(4) }
    SPEC
    [false,true].each do |runtime|
      result = run_case(body, runtime: runtime)
      assert_equal "proved", result["status"], result["issues"].inspect
      assert_equal 2, result.dig("counts","proved_assertions")
      assert_equal 1, result["groups"].length
    end
    refute_equal "proved", run_case(body.sub("at_most(4)", "at_most(2)"))["status"]
  end

  def test_message_count_and_spy
    body = <<~SPEC
      it do
        expect(Sink).to receive(:send_it).with(3).twice
        Ledger.post(2)
      end
      it do
        allow(Sink).to receive(:send_it)
        Ledger.post(1)
        expect(Sink).to have_received(:send_it).with(3).once
      end
    SPEC
    r = run_case(body)
    assert_equal "proved", r["status"], r["issues"].inspect
    assert_equal 2, r.dig("counts","proved_assertions")
    observed = run_case(body, runtime: true)
    assert_equal "proved", observed["status"], observed["issues"].inspect
    assert_equal 2, observed.dig("counts","proved_assertions")
    refute_equal "proved", run_case(body.sub("twice", "once"), runtime: true)["status"]
    refute_equal "proved", run_case(body.sub("twice", "once"))["status"]
    refute_equal "proved", run_case(body.sub("Ledger.post(2)", "Ledger.post(2) if false"))["status"]
  end
end
