#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "sqlite3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class RelationalReplay
    ROOT = File.expand_path("..", __dir__)
    KEYS = [nil, -1, 0].freeze
    AMOUNTS = [nil, -1, 0, 1].freeze
    DOMAIN = KEYS.product(AMOUNTS, KEYS, AMOUNTS, KEYS, KEYS).freeze
    THEOREMS = %w[where_and unknown_not_selected pushdown sorted order_preserves_bag
                  empty_aggregate aggregate_perm query_preservation].freeze
    SCHEMA = <<~SQL
      CREATE TABLE items (id INTEGER PRIMARY KEY, k INTEGER, amount INTEGER) STRICT;
      CREATE TABLE tags (id INTEGER PRIMARY KEY, k INTEGER) STRICT;
    SQL
    JOIN = "FROM items i INNER JOIN tags t ON i.k = t.k"
    PREDICATE = " WHERE NOT (i.amount = 0)"
    ORDER = " ORDER BY i.amount ASC NULLS FIRST, i.id ASC, t.id ASC"

    def self.with_database
      db = SQLite3::Database.new(":memory:")
      db.execute("PRAGMA read_uncommitted = 0")
      raise "unexpected SQLite isolation" unless db.get_first_value("PRAGMA read_uncommitted") == 0
      db.execute_batch(SCHEMA)
      db.transaction(:immediate) { yield db }
    ensure
      db&.close
    end

    def self.install(db, input)
      db.execute("DELETE FROM items")
      db.execute("DELETE FROM tags")
      db.execute("INSERT INTO items VALUES (1, ?, ?), (2, ?, ?)", input.first(4))
      db.execute("INSERT INTO tags VALUES (1, ?), (2, ?)", input.last(2))
    end

    def self.query(db, predicate, join: JOIN)
      from = join + predicate
      rows = db.execute("SELECT i.id, t.id, i.amount #{from}#{ORDER}")
      summary = db.get_first_row("SELECT COUNT(*), COUNT(i.amount), SUM(i.amount) #{from}")
      [rows, summary]
    end

    def command(*argv)
      r = @runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
      unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
        raise "relational oracle failed: #{r.spawn_error} #{r.stderr[0,200]} #{r.stdout[0,300]}"
      end
      @commands << { argv: argv, exit: r.exit_code, stdout_sha256: Digest::SHA256.hexdigest(r.stdout),
                     stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
      r.stdout
    end

    def compare(lines)
      raise "missing or extra inputs" unless lines.size == DOMAIN.size
      counts = Hash.new(0)
      mutations = {}
      self.class.with_database do |db|
        lines.zip(DOMAIN).each do |line, input|
          record = JSON.parse(line)
          self.class.install(db, input)
          all = self.class.query(db, "")
          subset = self.class.query(db, PREDICATE)
          observed = [input, all, subset]
          raise "query mismatch: #{observed.inspect} vs #{line}" unless observed.eql?(record)
          counts["empty"] += 1 if all.first.empty?
          counts["duplicates"] += 1 if all.first.map(&:last).uniq.size < all.first.size
          counts["null_only"] += 1 if !all.first.empty? && all.last[1].zero?
          counts["unknown"] += 1 if all.first.any? { |row| row.last.nil? }
          counts["mixed_null_order"] += 1 if all.first.any? { |r| r.last.nil? } && all.first.any? { |r| !r.last.nil? }
          counts["filtered_nonempty"] += 1 unless subset.first.empty?
          unless mutations.key?("null_equal")
            bad = self.class.query(db, "", join: JOIN.sub(" = ", " IS "))
            mutations["null_equal"] = { input: input, actual: all, mutant: bad } unless all == bad
          end
          unless mutations.key?("distinct")
            bad = db.get_first_value("SELECT COUNT(DISTINCT i.amount) #{JOIN}")
            mutations["distinct"] = { input: input, actual: all.last[1], mutant: bad } if bad != all.last[1]
          end
        end
      end
      raise "incomplete coverage" unless counts.size == 6 && counts.values.all?(&:positive?) && mutations.size == 2
      [counts, mutations]
    end

    def run
      Dir.mktmpdir("ml50-sql") do |dir|
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        @commands = []
        commit = command("git", "rev-parse", "HEAD").strip
        lean = command("lake", "env", "lean", "--version").strip
        command("lake", "build", "ML50.Relational")
        lines = command("lake", "env", "lean", "--run", "tools/ml50_relational.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.ExtendedIR.Relational")
        truth = [1, 0, nil]
        self.class.with_database do |db|
          truth.product(truth).each do |x, y|
            actual = db.get_first_row("SELECT ?1, ?2, ?1 AND ?2, NOT ?1", [x, y])
            raise "three-valued logic mismatch" unless actual.eql?(JSON.parse(lines.shift))
          end
        end
        counts, mutations = compare(lines)
        files = %w[formal/ML50/Relational.lean formal/ML50/ExtendedIR.lean tools/ml50_relational.lean
                   tools/ml50_relational.rb lib/ml50/lean_audit.rb lib/ml50/sdk/process_runner.rb lean-toolchain
                   test/ml50_relational_test.rb .github/workflows/ml50-profiles.yml]
        { commit: commit, criteria: %w[98.C1 98.C2 98.C3], commands: @commands, ruby: RUBY_DESCRIPTION,
          lean: lean, sqlite: SQLite3::SQLITE_VERSION, gem: SQLite3::VERSION, dialect: "SQLite STRICT",
          ddl: SCHEMA, isolation: "private in-memory database, BEGIN IMMEDIATE, read_uncommitted=0, single connection",
          join: JOIN, predicates: ["", PREDICATE], order: ORDER, enumeration: "exhaustive, deterministic",
          keys: KEYS, amounts: AMOUNTS, inputs: DOMAIN.size, truth_table_pairs: 9, cases: counts,
          inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(DOMAIN)), mutations: mutations,
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          axioms: axioms, statements: statements, trusted: %w[Lean.kernel Lean.runtime SQLite Ruby],
          limitations: %w[fixed_query_templates no_concurrent_clients no_other_dialects
                          bounded_SQLite_integers mathematical_Int_model SQL_parser_unproved] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::RelationalReplay.new.run) if $PROGRAM_NAME == __FILE__
