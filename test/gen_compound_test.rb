# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_app"

class GenCompoundTest < Minitest::Test
  ROOT = File.expand_path("fixtures/gen_extended/compound", __dir__)
  APP = RailsFormal::GenApp

  def decode(source, positive = true)
    node = Prism.parse(source).value.statements.body.first
    RailsFormal::GenCompound.decode(node, positive: positive)
  end

  def test_all_or_nothing
    a = "change { A.count }.by(1)"
    b = "change { B.count }.by(2)"
    c = "change { C.count }.by(3)"
    assert_equal [1,2,3], decode("#{a}.and(#{b}.and(#{c}))").map { |e| e["expected"] }
    assert_equal [1,2], decode("#{a} & #{b}").map { |e| e["expected"] }
    assert_nil decode("#{a}.and(#{b})", false)
    ["#{a}.or(#{b})", "#{a}.and(custom)", "#{a}&.and(#{b})", "#{a}.and(#{b}) {}",
     "#{a}.and(#{b}, #{c})", "#{a}.and(#{b}).and(custom)"].each { |src| assert_nil decode(src), src }
  end

  def test_ambiguous_orders
    first = "expect(Out).to receive(:start).ordered"
    last = "expect(Out).to receive(:stop).ordered"
    [first, last.delete_suffix(".ordered"), last.sub(".to ", ".not_to "),
     last.sub(".ordered", ".twice.ordered")].each do |bad|
      assert_nil RailsFormal::GenOrdered.decode(Prism.parse([first,bad,"Bus.send(4)"].join("\n")).value.statements.body)
    end
  end

  def test_job_database_and_order
    scan = APP.analyze(ROOT, {}, nil)
    targets = scan.fetch("groups").map { |g| g["target"] }
    assert_equal 4, targets.uniq.size, scan["issues"].inspect
    assert_includes targets, "Submit.run#perform_enqueued_jobs#change(Entry.count).by"
    assert_includes targets, "Submit.run#perform_enqueued_jobs#change(Receipt.count).by"
    rules = targets.to_h do |target|
      body = target.include?("#mock(") ? {"op"=>"const","value"=>true} : {"op"=>"var","name"=>"x"}
      [target, {"pre"=>{"op"=>"const","value"=>true},"body"=>body}]
    end
    [false,true].each do |runtime|
      result = APP.analyze(ROOT, rules, nil, runtime: runtime)
      assert_equal "proved", result["status"], result["issues"].inspect
      assert_equal 6, result.dig("counts","proved_assertions")
      assert_equal targets.sort, result["groups"].map { |g| g["target"] }.sort
    end
    Dir.mktmpdir do |dir|
      setup = File.read(File.join(ROOT,"setup.rb")).sub("../../gen09", File.expand_path("../../gen09",ROOT))
      File.binwrite(File.join(dir,"setup.rb"), setup.sub("; Entry.create!", "").sub(/first\(n\)\s+last/, "last; first(n)"))
      FileUtils.cp_r(File.join(ROOT,"spec"), dir)
      failed = APP.analyze(dir, rules, nil, runtime: true)
      refute_equal "proved", failed["status"]
      assert_equal 0, failed.dig("counts","proved_assertions"), failed.inspect
      refute_empty failed["issues"]
    end
  end
end
