# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

class ML50RailsPaymentTest < Minitest::Test
  ROOT = File.expand_path("fixtures/ml50/dogfood", __dir__)
  SERVICE = File.expand_path("fixtures/extraction_candidates/neutral_rails_app/app/services/fee_service.rb", __dir__)

  def test_live_rails_payment_domain_and_changed_service
    out, err, status = Open3.capture3(ENV.fetch("PYTHON_BIN", "python3"), File.join(ROOT, "ruby/oracle.py"), stdin_data: "")
    assert status.success?, err
    expected = JSON.parse(out)
    assert_equal (0..3).to_a.product((0..751).to_a), expected.map { |row| row.take(2) }
    report = replay(SERVICE, expected.map { |row| row.take(2) })
    assert_equal expected, report.fetch("decisions")
    lean, errors, result = Open3.capture3("lake", "env", "lean", "--run", "formal/ML50/DogfoodPolicy.lean",
                                         chdir: File.expand_path("..", __dir__))
    assert result.success?, errors
    refute_includes lean, "sorryAx"
    decisions = lean.lines.filter_map do |line|
      line.strip.split(",").map(&:to_i) if line.strip.match?(/\A-?\d+(?:,-?\d+){5}\z/)
    end
    assert_equal report.fetch("decisions"), decisions
    require_relative "../lib/rails_formal/quote_reference"
    assert_equal decisions, expected.map { |role, amount, *| [role, amount, *RailsFormal::QuoteReference.decision(role, amount)] }
    assert_equal [422] * 6, report.fetch("rejections")
    frame = report.fetch("database")
    assert_equal 0, frame.fetch("read_uncommitted")
    assert_equal [[1, 0, 1], [2, 0, nil]], frame.dig("before", "items")
    assert_equal [[1, 0], [2, 0]], frame.dig("before", "tags")
    assert_equal [4, 2, 2], frame.dig("before", "query", 1)
    assert_equal frame.fetch("before"), frame.fetch("durable")
    assert_equal frame.fetch("before"), frame.fetch("visible")
    assert_equal 0, frame.fetch("changes")
    assert_empty frame.fetch("statements")
    assert_equal ["allowed?", "approved?", "fee", "net"], report.fetch("sources").keys.sort
    fee = report.fetch("sources").fetch("fee")
    assert_equal [4, 6], fee.fetch("lines")
    assert_equal Digest::SHA256.file(SERVICE).hexdigest, fee.fetch("sha256")
    report.fetch("sources").each_value do |source|
      assert_equal 3008, source.fetch("calls")
      path = source.fetch("file") == "fee_service.rb" ? SERVICE : File.join(ROOT, "ruby", source.fetch("file"))
      first, last = source.fetch("lines")
      assert_equal File.readlines(path)[(first - 1)...last].join.strip, source.fetch("source").gsub("\r\n", "\n")
    end

    Dir.mktmpdir do |dir|
      path = File.join(dir, "fee_service.rb")
      File.write(path, File.read(SERVICE).sub("< 375", "<= 375"))
      sample = expected.select { |role, amount, *| role == 2 && (374..376).cover?(amount) }
      changed = replay(path, sample.map { |row| row.take(2) })
      refute_equal fee.fetch("sha256"), changed.dig("sources", "fee", "sha256")
      assert_equal [[[2, 375, 1, 1, 40, 415], [2, 375, 1, 1, 42, 417]]],
                   sample.zip(changed.fetch("decisions")).reject { |a, b| a == b }
    end
  end

  def test_identical_response_can_hide_a_committed_or_rolled_back_write
    Dir.mktmpdir do |dir|
      path = File.join(dir, "fee_service.rb")
      %w[COMMIT ROLLBACK].each do |finish|
        effect = <<~RUBY
          db = ActiveRecord::Base.connection.raw_connection
          db.execute("BEGIN IMMEDIATE")
          db.execute("UPDATE items SET amount = 2 WHERE id = 1")
          db.execute("#{finish}")
        RUBY
        File.write(path, File.read(SERVICE).sub("def self.fee(amount)", "def self.fee(amount)\n#{effect}"))
        result = replay(path, [[2, 375]])
        assert_equal [[2, 375, 1, 1, 40, 415]], result.fetch("decisions")
        frame = result.fetch("database")
        assert_equal ["BEGIN IMMEDIATE", "UPDATE items SET amount = 2 WHERE id = 1", finish],
                     frame.fetch("statements")
        assert_equal 1, frame.fetch("changes")
        assert_equal frame.fetch("visible"), frame.fetch("durable")
        if finish == "COMMIT"
          assert_equal [4, 2, 4], frame.dig("durable", "query", 1)
          refute_equal frame.fetch("before"), frame.fetch("durable")
        else
          assert_equal frame.fetch("before"), frame.fetch("durable")
        end
      end
    end
  end

  private

  def replay(service, inputs)
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), service,
                                     stdin_data: JSON.generate(inputs))
    assert status.success?, err
    JSON.parse(out)
  end
end
