# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/checkout_git"

# G101. The collector runs as a separate process. Do not use its oracle,
# comparison helpers, submitted paths or reported totals to derive expectations.
class ML50PaymentContractTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  LANGUAGES = %w[kotlin python ruby rust].freeze
  LIBRARY = Gem.win_platform? ? "fee.dll" : "fee.so"

  def parse(bytes)
    JSON.parse(bytes, allow_duplicate_key: false, create_additions: false)
  end

  def read(dir, name)
    parse(File.binread(File.join(dir, name)))
  end

  def expected_payment(role, amount)
    fee = amount / 10 + (amount >= 375 ? 3 : 5)
    ceiling = [0, 250, 750, 0].fetch(role)
    approved = amount.positive? && amount <= ceiling
    allowed = ceiling.positive? && amount.between?(1, 750)
    [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, approved ? amount + fee : 0]
  end

  def check_rows(rows, label)
    assert_equal 3008, rows.length, label
    rows.each_with_index do |row, index|
      role, amount = index.divmod(752)
      assert yield(role, amount).eql?(row), "#{label} role=#{role} amount=#{amount}"
    end
  end

  def check_native(dir, build, mutation = nil)
    data = read(dir, "#{build}/native.json")
    digest = Digest::SHA256.file(File.join(dir, build, LIBRARY)).hexdigest
    [data.fetch("observations"), data.fetch("fiddle").fetch("observations")].each do |observer|
      assert_equal digest, observer.fetch("library_sha256")
      calls = observer.fetch("calls").dup
      assert [nil, 2, nil].eql?(calls.pop)
      check_rows(calls, build) do |role, amount|
        if amount == 751 && mutation != 751
          [751, 1, 0xA5A5A5A5]
        else
          fee = expected_payment(role, amount).fetch(4)
          fee += 2 if mutation == 375 && amount == 375
          [amount, 0, fee]
        end
      end
    end
    return unless mutation

    expected = (0..3).map { |role| [role, mutation] }
    assert expected.eql?(read(dir, "#{build}/differences.json"))
  end

  def check_consumer(dir, language, comparison, head)
    id = "W95.2.#{language}"
    record = read(dir, "evidence.json")
    assert_equal [head, false, true, true, "observed", id, false],
                 record.fetch_values("head", "dirty_at_start", "inputs_unchanged", "workspace_digests_match",
                                     "result", "consumer", "close_allowed")
    assert comparison.eql?(record.fetch("comparison"))
    assert [id, "W95.7", "W191.1", 3004, 4].eql?(comparison.fetch_values(
      "consumer", "payment_contract", "native_contract", "shared_fee_matches", "range_errors"
    ))
    expected = (0..3).map do |role|
      { "role" => role, "allowed" => false, "approved" => false, "payment_fee" => 78, "net" => 0, "native_status" => 1 }
    end
    assert expected.eql?(comparison.fetch("at_751"))
    packets = Dir.glob("#{language}/*/run.json", base: dir)
    assert_equal 1, packets.size
    assert_equal packets, record.fetch("packet_records")
    packet = read(dir, packets.first)
    assert_equal [id, language, head, "W95.7", "W95.3", "executed", 0],
                 packet.fetch_values("id", "language", "head", "contract", "next_work_id", "result", "exit")
    artifact = File.join(File.dirname(packets.first), "#{language}.json")
    assert_equal Digest::SHA256.file(File.join(dir, artifact)).hexdigest, packet.fetch("artifact_sha256")
    check_rows(read(dir, artifact).fetch("rows"), id) { |role, amount| expected_payment(role, amount) }
    check_native(dir, language)
    [375, 751].each { |amount| check_native(dir, "mutant-#{amount}", amount) }
  end

  def test_rejects_shared_observer_error_at_the_threshold
    Dir.mktmpdir do |dir|
      build = File.join(dir, "mutant-375")
      Dir.mkdir(build)
      File.binwrite(File.join(build, LIBRARY), "fixture")
      calls = (0..751).map { |n| n == 751 ? [n, 1, 0xA5A5A5A5] : [n, 0, n.div(10) + (n <= 375 ? 5 : 3)] }
      observer = { library_sha256: Digest::SHA256.hexdigest("fixture"), calls: calls * 4 + [[nil, 2, nil]] }
      save = lambda do
        File.binwrite(File.join(build, "native.json"), JSON.generate(observations: observer, fiddle: { observations: observer }))
      end
      File.binwrite(File.join(build, "differences.json"), JSON.generate((0..3).map { |role| [role, 375] }))
      save.call
      check_native(dir, "mutant-375", 375)
      observer[:calls][375] = [375, 0, 40]
      save.call
      failure = assert_raises(Minitest::Assertion) { check_native(dir, "mutant-375", 375) }
      assert_includes failure.message, "role=0 amount=375"
    end
  end

  def test_four_fresh_consumers_and_both_native_mutations
    env = RailsFormal::CheckoutGit::ENVIRONMENT
    head, status = Open3.capture2(env, "git", "rev-parse", "HEAD", chdir: ROOT)
    assert status.success?
    Dir.mktmpdir do |tmp|
      destination = File.join(tmp, "private")
      out, err, status = Open3.capture3(env, RbConfig.ruby, "tools/ml50_payment_boundary_evidence.rb",
                                       "--all", destination, chdir: ROOT)
      assert status.success?, "fresh G101 comparison incomplete"
      assert_empty err
      report = parse(out)
      assert [["95.G101"], 12_032, %w[ctypes fiddle], "unknown", false].eql?(
        report.fetch_values("criteria", "inputs", "observers", "runtime_equivalence", "close_allowed")
      )
      comparisons = report.fetch("comparisons")
      assert_equal LANGUAGES, comparisons.keys.sort
      LANGUAGES.each do |language|
        check_consumer(File.join(destination, language), language, comparisons.fetch(language), head.strip)
      end
    end
  end
end
