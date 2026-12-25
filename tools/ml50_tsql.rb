# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module TSQLAggregate
  module_function

  FIXTURE = "test/fixtures/ml50/tsql139/aggregate.sql"
  SOURCE = "d2d2aa55389e2e32de9945225f70a6701708b48540688afe3cda855fdad4d379"
  INVALID = ["X 5 0 1", "a 2147483648 0 0", "A -2147483649 1 1", "B 0.1 1 0", "N 0 2 0", "A N 0 2"].freeze
  CHANGES = [
    ["100_CI_AS", "100_CS_AS"], ["100_CS_AS", "100_CI_AS"],
    ["ELSE -1 END", "ELSE 0 END"], ["ROUND(@amount, 2)", "ROUND(@amount, 2, 1)"],
    ["@ci = 1", "@cs = 1"], ["ISNULL(@cents, 0)", "ISNULL(@cents, 1)"],
    ["IF @abort = 1", "IF @abort = 0"], ["IF @fail = 1", "IF @fail = 0"]
  ].freeze

  def domain
    random = Random.new(139)
    amounts = ["N", -2**31, -1005, -15, -5, -4, 0, 4, 5, 14, 15, 995, 2**31 - 1]
    amounts << random.rand(-2**31...2**31) until amounts.size == 48
    %w[N A a B].product(amounts, [0, 1], [0, 1]).map { |r| r.join(" ") }
  end

  def oracle(row)
    tag, raw, abort, fail = row.split
    ci, cs = { "N" => [-1, -1], "A" => [1, 1], "a" => [1, 0], "B" => [0, 0] }.fetch(tag)
    cents = raw == "N" ? nil : Rational(Integer(raw), 10).round(half: :up)
    tail = if fail == "1"
             [2627, abort == "1" ? -1 : 1, 1, 125, 0]
           else
             [0, 0, 2, 125 + (ci == 1 ? cents.to_i : 0), 0]
           end
    [ci, cs, cents || "N", *tail].join(" ")
  end

  def script(src, rows)
    calls = rows.map do |row|
      tag, raw, ab, fail = row.split
      name = { "N" => "NULL", "A" => "'A'", "a" => "'a'", "B" => "'B'" }.fetch(tag)
      raise "invalid row" unless row.split.size == 4 && [ab, fail].all? { |b| %w[0 1].include?(b) }
      amount = raw == "N" ? "NULL" : Integer(raw, 10)
      raise "integer overflow" unless amount == "NULL" || amount.between?(-2**31, 2**31-1)

      "DELETE FROM #ledger; INSERT #ledger VALUES (0,125); EXEC #aggregate #{name}, #{amount}, #{ab}, #{fail};"
    end
    <<~SQL
      SET NOCOUNT ON;
      SET IMPLICIT_TRANSACTIONS OFF;
      IF CONVERT(int,SERVERPROPERTY('ProductMajorVersion')) <> 16 THROW 51001, 'Requires SQL Server 2022', 1;
      CREATE TABLE #ledger(id int PRIMARY KEY, cents int NOT NULL);
      GO
      #{src}
      GO
      #{calls.join("\n")}
      GO
    SQL
  end

  def native(src, rows)
    server = ENV.fetch("ML50_SQLSERVER_TEST", "")
    raise "SQL Server 2022 test instance required" unless server.match?(/\A[A-Za-z0-9][A-Za-z0-9_.\\,-]*\z/)
    exe = ENV.fetch("ML50_SQLCMD", "sqlcmd")
    args = [exe, "-S", server, "-d", "tempdb", "-E", "-b", "-X1", "-l", "15", "-t", "120", "-h", "-1", "-W", "-s", "|"]
    out, err, status = Open3.capture3(*args, stdin_data: script(src, rows))
    raise "sqlcmd failed" unless status.success? && err.empty?
    values = out.lines.map { |s| s.strip.split("|").map(&:strip).join(" ") }.reject(&:empty?)
    raise "incomplete results" unless values.size == rows.size
    values
  end

  def verify(tmp, model_only:)
    src = File.read(FIXTURE).gsub("\r\n", "\n")
    raise "unreviewed procedure" unless Digest::SHA256.hexdigest(src) == SOURCE
    scale = Integer(src.match(/ROUND\(@amount, (\d+)\)/)[1])
    nodes = src.lines.each_with_index.map { |s, i| { text: s.strip, span: [i+1, s.index(s.strip)+1, s.chomp.size] } }
    rows = domain
    check, file = %w[Check.lean reverse.sql].map { |s| File.join(tmp, s) }
    File.binwrite(check, File.read("tools/ml50_tsql.lean.in").sub("-- LOWERED", scale.to_s))
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, file,
                                     stdin_data: (rows + INVALID).join("\n") + "\n")
    raise "Lean failed #{err} #{out[0, 250]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    names = %w[source_matches null_unknown case_distinction null_no_credit missing_amount half_away safe_aggregate commit_sum rollback abort_effect no_open_transaction]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.TSQL")
    raise "invalid input accepted" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |row| oracle(row) }
    reverse = File.read(file).gsub("\r\n", "\n")
    result = { inputs: rows, seed: 139, invalid: INVALID, lean: lines, reverse: reverse,
               ir: { nodes: nodes, scale: scale }, axioms: axioms, statements: statements,
               native_status: "blocked", release_eligible: false }
    return result if model_only

    result[:source] = native(src, rows)
    result[:regenerated] = native(reverse, rows)
    raise "SQL Server mismatch" unless result[:source] == lines && result[:regenerated] == lines
    result[:mutants] = CHANGES.map do |a, b|
      variant = src.gsub(a, b)
      actual = native(variant, rows)
      i = actual.each_index.find { |j| actual[j] != lines[j] }
      raise "surviving mutation" unless i
      raise "unstable witness" unless native(variant, [rows[i]]) == [actual[i]]
      { change: [a, b], input: rows[i], expected: lines[i], actual: actual[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_tsql.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir { |dir| puts JSON.generate(TSQLAggregate.verify(dir, model_only: !ARGV.empty?)) }
end
