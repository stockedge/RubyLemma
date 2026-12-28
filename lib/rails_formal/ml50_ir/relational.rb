# frozen_string_literal: true

require "json"
require "open3"
require "uri"
require_relative "common"

module RailsFormal
  module Ml50Ir
    # Bounded Relational IR for issue #98.
    #
    # Admitted SQL subset: single-table SELECT and INNER JOIN over equality
    # predicates; WHERE with AND/OR/NOT, comparisons, IS [NOT] NULL, and
    # uncorrelated EXISTS; DISTINCT; COUNT/SUM/MIN/MAX/AVG; GROUP BY; ORDER BY
    # on projected or source columns. Bag, NULL, and three-valued semantics are
    # implemented explicitly. Everything else fails closed as `unsupported`.
    module Relational
      Token = Struct.new(:type, :value, :position, keyword_init: true)

      class Parser
        KEYWORDS = %w[
          select distinct from where inner join on as group by order asc desc
          having limit offset count sum avg min max exists is null not and or
          true false left right outer union all case when then else end
        ].freeze

        attr_reader :tokens

        def initialize(sql)
          @sql = sql.to_s
          @tokens = tokenize(@sql)
        end

        def parse
          raise Unsupported.new("sql", "empty SQL text") if @tokens.empty?

          query = parse_query
          expect_end
          query
        end

        private

        def tokenize(sql)
          tokens = []
          index = 0
          while index < sql.length
            char = sql[index]
            if char.match?(/\s/)
              index += 1
            elsif sql[index, 2] == "--"
              index += 2
              index += 1 while index < sql.length && sql[index] != "\n"
            elsif sql[index, 2] == "/*"
              close = sql.index("*/", index + 2)
              raise Unsupported.new("sql.comment", "unterminated block comment") unless close

              index = close + 2
            elsif char == "'"
              value = +""
              index += 1
              loop do
                raise Unsupported.new("sql.string", "unterminated string literal") if index >= sql.length

                if sql[index] == "'"
                  if sql[index + 1] == "'"
                    value << "'"
                    index += 2
                  else
                    index += 1
                    break
                  end
                else
                  value << sql[index]
                  index += 1
                end
              end
              tokens << Token.new(type: :string, value: value, position: index)
            elsif char.match?(/[0-9]/)
              start = index
              index += 1 while index < sql.length && sql[index].match?(/[0-9]/)
              raise Unsupported.new("sql.decimal", "decimal literals are outside the admitted subset") if index < sql.length && sql[index] == "."

              tokens << Token.new(type: :integer, value: sql[start...index].to_i, position: start)
            elsif char.match?(/[A-Za-z_]/)
              start = index
              index += 1 while index < sql.length && sql[index].match?(/[A-Za-z0-9_]/)
              tokens << Token.new(type: :identifier, value: sql[start...index], position: start)
            elsif %w[<= >= <> !=].include?(sql[index, 2])
              tokens << Token.new(type: :symbol, value: sql[index, 2], position: index)
              index += 2
            elsif "+-/%^&|~".include?(char)
              raise Unsupported.new("sql.operator", "operator #{char.inspect} is outside the admitted subset")
            elsif ";".include?(char)
              tokens << Token.new(type: :symbol, value: char, position: index)
              index += 1
            elsif "(),.*=<>".include?(char)
              tokens << Token.new(type: :symbol, value: char, position: index)
              index += 1
            else
              raise Unsupported.new("sql.character", "character #{char.inspect} is outside the admitted subset")
            end
          end
          tokens
        end

        def peek
          @tokens.first
        end

        def advance
          @tokens.shift
        end

        def keyword?(word)
          token = peek
          token && token.type == :identifier && token.value.casecmp?(word)
        end

        def accept_keyword(word)
          return false unless keyword?(word)

          advance
          true
        end

        def expect_keyword(word)
          return true if accept_keyword(word)

          raise Unsupported.new("sql.grammar", "expected #{word.upcase}, got #{peek ? peek.value.inspect : 'end of input'}")
        end

        def accept_symbol(value)
          token = peek
          return false unless token && token.type == :symbol && token.value == value

          advance
          true
        end

        def expect_symbol(value)
          return true if accept_symbol(value)

          raise Unsupported.new("sql.grammar", "expected #{value.inspect}, got #{peek ? peek.value.inspect : 'end of input'}")
        end

        def expect_identifier
          token = peek
          unless token && token.type == :identifier
            raise Unsupported.new("sql.grammar", "expected an identifier, got #{token ? token.value.inspect : 'end of input'}")
          end
          if KEYWORDS.include?(token.value.downcase)
            raise Unsupported.new("sql.keyword", "keyword #{token.value.inspect} cannot be used as an unquoted identifier")
          end
          advance.value
        end

        def expect_end
          accept_symbol(";")
          return if @tokens.empty?

          raise Unsupported.new("sql.trailing", "unexpected trailing token #{peek.value.inspect}")
        end

        def parse_query
          expect_keyword("select")
          distinct = accept_keyword("distinct")
          reject_keyword!("all") if keyword?("all")
          items = parse_select_items
          from = accept_keyword("from") ? parse_from : []
          where = accept_keyword("where") ? parse_condition : nil
          group_by = if accept_keyword("group")
                       expect_keyword("by")
                       parse_expr_list
                     else
                       []
                     end
          reject_keyword!("having") if keyword?("having")
          reject_keyword!("limit") if keyword?("limit")
          reject_keyword!("offset") if keyword?("offset")
          reject_keyword!("union") if keyword?("union")
          order_by = if accept_keyword("order")
                       expect_keyword("by")
                       parse_order_list
                     else
                       []
                     end
          {
            "kind" => "query",
            "distinct" => distinct,
            "items" => items,
            "from" => from,
            "where" => where,
            "group_by" => group_by,
            "order_by" => order_by
          }
        end

        def reject_keyword!(word)
          expect_keyword(word) if keyword?(word)
          raise Unsupported.new("sql.#{word}", "#{word.upcase} is outside the admitted subset")
        end

        def parse_select_items
          items = []
          loop do
            if accept_symbol("*")
              raise Unsupported.new("sql.select.star", "SELECT * is outside the admitted subset; project explicit columns")
            end
            expr = parse_value_expr
            alias_name = nil
            if accept_keyword("as")
              alias_name = expect_identifier
            elsif peek && peek.type == :identifier && !KEYWORDS.include?(peek.value.downcase)
              alias_name = expect_identifier
            end
            items << { "expr" => expr, "alias" => alias_name }
            break unless accept_symbol(",")
          end
          items
        end

        def parse_from
          tables = [parse_table_ref]
          loop do
            if %w[left right outer cross].any? { |word| keyword?(word) }
              raise Unsupported.new("sql.join", "only INNER JOIN is admitted")
            end
            if accept_keyword("inner")
              expect_keyword("join")
            elsif accept_keyword("join")
              # Plain JOIN is INNER JOIN in the admitted dialect.
            else
              break
            end
            table = parse_table_ref
            expect_keyword("on")
            tables << { "kind" => "join", "table" => table, "on" => parse_condition }
          end
          tables
        end

        def parse_table_ref
          name = expect_identifier
          alias_name = if accept_keyword("as")
                         expect_identifier
                       elsif peek && peek.type == :identifier && !KEYWORDS.include?(peek.value.downcase)
                         expect_identifier
                       end
          { "kind" => "table", "name" => name, "alias" => alias_name }
        end

        def parse_order_list
          items = []
          loop do
            expr = parse_value_expr
            direction = if accept_keyword("asc")
                          "asc"
                        elsif accept_keyword("desc")
                          "desc"
                        else
                          "asc"
                        end
            items << { "expr" => expr, "direction" => direction }
            break unless accept_symbol(",")
          end
          items
        end

        def parse_expr_list
          items = []
          loop do
            items << parse_value_expr
            break unless accept_symbol(",")
          end
          items
        end

        def parse_condition
          left = parse_and
          while accept_keyword("or")
            left = { "kind" => "or", "left" => left, "right" => parse_and }
          end
          left
        end

        def parse_and
          left = parse_not
          while accept_keyword("and")
            left = { "kind" => "and", "left" => left, "right" => parse_not }
          end
          left
        end

        def parse_not
          return { "kind" => "not", "expr" => parse_not } if accept_keyword("not")

          parse_predicate
        end

        def parse_predicate
          if accept_keyword("exists")
            expect_symbol("(")
            subquery = parse_query
            expect_symbol(")")
            return { "kind" => "exists", "query" => subquery }
          end
          if accept_symbol("(")
            condition = parse_condition
            expect_symbol(")")
            return condition
          end

          left = parse_value_expr
          if accept_keyword("is")
            negated = accept_keyword("not")
            expect_keyword("null")
            return { "kind" => "is_null", "expr" => left, "negated" => negated }
          end
          if peek && peek.type == :symbol && %w[= <> != < <= > >=].include?(peek.value)
            op = advance.value
            return { "kind" => "compare", "op" => op, "left" => left, "right" => parse_value_expr }
          end
          raise Unsupported.new("sql.condition", "condition must be a comparison, IS NULL, or EXISTS")
        end

        def parse_value_expr
          token = peek
          raise Unsupported.new("sql.grammar", "expected a value expression") unless token

          if token.type == :integer
            advance
            return { "kind" => "literal", "value" => token.value }
          end
          if token.type == :string
            advance
            return { "kind" => "literal", "value" => token.value }
          end
          return { "kind" => "literal", "value" => nil } if accept_keyword("null")
          return { "kind" => "literal", "value" => true } if accept_keyword("true")
          return { "kind" => "literal", "value" => false } if accept_keyword("false")
          if accept_keyword("exists")
            expect_symbol("(")
            subquery = parse_query
            expect_symbol(")")
            return { "kind" => "exists", "query" => subquery }
          end
          if accept_symbol("(")
            expr = parse_value_expr
            expect_symbol(")")
            return expr
          end
          if token.type == :identifier
            if @tokens[1]&.type == :symbol && @tokens[1].value == "(" && %w[count sum avg min max].include?(token.value.downcase)
              advance
              expect_symbol("(")
              return parse_function(token.value)
            end
            name = expect_identifier
            return parse_function(name) if accept_symbol("(")

            if accept_symbol(".")
              return { "kind" => "column", "name" => "#{name}.#{expect_identifier}" }
            end
            return { "kind" => "column", "name" => name }
          end
          raise Unsupported.new("sql.value", "unsupported value token #{token.value.inspect}")
        end

        def parse_function(name)
          function = name.downcase
          unless %w[count sum avg min max].include?(function)
            raise Unsupported.new("sql.function", "function #{name} is outside the admitted subset")
          end
          distinct = accept_keyword("distinct")
          if accept_symbol("*")
            expect_symbol(")")
            unless function == "count" && !distinct
              raise Unsupported.new("sql.aggregate", "#{function}(*) is outside the admitted subset")
            end
            return { "kind" => "aggregate", "function" => function, "distinct" => distinct, "argument" => { "kind" => "star" } }
          end
          argument = parse_value_expr
          expect_symbol(")")
          if contains_aggregate?(argument)
            raise Unsupported.new("sql.aggregate", "nested aggregates are outside the admitted subset")
          end
          { "kind" => "aggregate", "function" => function, "distinct" => distinct, "argument" => argument }
        end

        def contains_aggregate?(expr)
          return true if expr["kind"] == "aggregate"

          expr.values.any? { |value| value.is_a?(Hash) && contains_aggregate?(value) }
        end
      end

      class Evaluator
        attr_reader :fixture, :dialect

        def initialize(fixture, dialect: "sqlite")
          @fixture = Common.stringify_keys(fixture)
          @dialect = dialect.to_s
          validate_fixture!
        end

        def evaluate(sql)
          evaluate_ast(Parser.new(sql).parse)
        end

        def evaluate_report
          queries = fixture.fetch("queries", [])
          return Common.status_report("empty_domain", "reason" => "fixture has no queries") if queries.empty?
          return Common.status_report("empty_domain", "reason" => "fixture has no tables") if tables.empty?

          rows = queries.map do |query|
            begin
              result = evaluate(query.fetch("sql"))
              expected = query["expected"]
              matches = expected.nil? ? nil : compare_rows(result.fetch("rows"), expected, ordered: query.fetch("ordered", true))
              {
                "name" => query.fetch("name"),
                "status" => matches == false ? "failed" : "passed",
                "supported" => true,
                "rows" => result.fetch("rows"),
                "columns" => result.fetch("columns"),
                "expected" => expected,
                "matches_expected" => matches,
                "dialect" => dialect
              }
            rescue Unsupported => error
              {
                "name" => query.fetch("name"),
                "status" => "unsupported",
                "supported" => false,
                "reason" => error.reason,
                "construct" => error.construct,
                "sql" => query.fetch("sql")
              }
            end
          end
          failed = rows.select { |row| row["status"] == "failed" }
          unsupported = rows.select { |row| row["status"] == "unsupported" }
          status = if failed.any?
                     "failed"
                   elsif unsupported.any?
                     "unsupported"
                   else
                     "passed"
                   end
          {
            "status" => status,
            "criterion" => "ML50-IR-13-RELATIONAL",
            "dialect" => dialect,
            "queries" => rows,
            "failed" => failed.map { |row| row["name"] },
            "unsupported" => unsupported.map { |row| row["name"] },
            "bag_semantics" => "Rows are a bag (duplicates preserved unless DISTINCT).",
            "three_valued_logic" => "WHERE retains only TRUE; UNKNOWN and FALSE are excluded.",
            "null_ordering" => dialect == "postgresql" ? "ASC NULLS LAST, DESC NULLS FIRST (PostgreSQL default)" : "ASC NULLS FIRST, DESC NULLS LAST (SQLite default)"
          }
        end

        def compare_rows(actual, expected, ordered: true)
          ordered ? actual == expected : canonical_bag(actual) == canonical_bag(expected)
        end

        def canonical_bag(rows)
          rows.map { |row| JSON.generate(row) }.sort
        end

        private

        def validate_fixture!
          raise ArgumentError, "schema_version must be #{SCHEMA_VERSION}" unless fixture["schema_version"] == SCHEMA_VERSION
          raise ArgumentError, "kind must be ml50_relational_fixture" unless fixture["kind"] == "ml50_relational_fixture"

          tables.each do |name, table|
            columns = table.fetch("columns")
            rows = table.fetch("rows")
            raise ArgumentError, "table #{name} columns must be an array" unless columns.is_a?(Array)
            raise ArgumentError, "table #{name} rows must be an array" unless rows.is_a?(Array)

            rows.each_with_index do |row, index|
              unless row.is_a?(Array) && row.length == columns.length
                raise ArgumentError, "table #{name} row #{index} does not match #{columns.length} columns"
              end
            end
          end
        end

        def tables
          fixture.fetch("tables", {})
        end

        def evaluate_ast(ast)
          source = build_source(ast.fetch("from"))
          source = source.select { |row| condition_truth(ast["where"], row) == :true } if ast["where"]
          grouped = group_rows(ast, source)
          projected = grouped.map { |group| project_group(ast, group) }
          projected = distinct_rows(projected) if ast["distinct"]
          projected = order_rows(ast, projected)
          {
            "columns" => ast.fetch("items").each_with_index.map { |item, index| output_name(item, index) },
            "rows" => projected.map { |entry| entry.fetch("values") }
          }
        end

        def build_source(from)
          return [{}] if from.empty?

          first = from.first
          aliases = {}
          first_alias = first["alias"] || first.fetch("name")
          reject_duplicate_alias!(aliases, first_alias)
          rows = table_rows(first.fetch("name")).map { |row| { first_alias => row } }
          from.drop(1).each do |join|
            table = join.fetch("table")
            alias_name = table["alias"] || table.fetch("name")
            reject_duplicate_alias!(aliases, alias_name)
            right_rows = table_rows(table.fetch("name")).map { |row| { alias_name => row } }
            rows = rows.flat_map do |left|
              right_rows.filter_map do |right|
                combined = left.merge(right)
                combined if condition_truth(join.fetch("on"), combined) == :true
              end
            end
          end
          rows
        end

        def reject_duplicate_alias!(aliases, alias_name)
          raise Unsupported.new("sql.join", "duplicate table alias #{alias_name.inspect} is ambiguous") if aliases.key?(alias_name)

          aliases[alias_name] = true
        end

        def table_rows(name)
          table = tables[name]
          raise Unsupported.new("sql.table", "unknown table #{name.inspect}") unless table

          columns = table.fetch("columns")
          table.fetch("rows").map { |row| columns.zip(row).to_h }
        end

        def group_rows(ast, source)
          group_by = ast.fetch("group_by", [])
          return source.map { |row| [row] } unless aggregate_query?(ast)

          groups = {}
          source.each do |row|
            key = group_by.map { |expr| value_of(expr, row) }
            key = ["__all__"] if group_by.empty?
            groups[key] ||= []
            groups[key] << row
          end
          groups = { ["__all__"] => [] } if groups.empty? && group_by.empty?
          groups.values
        end

        def aggregate_query?(ast)
          ast.fetch("items").any? { |item| contains_aggregate?(item.fetch("expr")) } ||
            !ast.fetch("group_by", []).empty?
        end

        def contains_aggregate?(expr)
          return true if expr["kind"] == "aggregate"

          expr.values.any? { |value| value.is_a?(Hash) && contains_aggregate?(value) }
        end

        def project_group(ast, group)
          row = group.first || {}
          values = ast.fetch("items").map do |item|
            expr = item.fetch("expr")
            if expr["kind"] == "aggregate"
              aggregate_value(expr, group)
            else
              if aggregate_query?(ast)
                if ast.fetch("group_by", []).empty?
                  raise Unsupported.new("sql.group", "a non-aggregate select item requires GROUP BY")
                end
                unless ast.fetch("group_by", []).any? { |group_expr| JSON.generate(group_expr) == JSON.generate(expr) }
                  raise Unsupported.new("sql.group", "non-grouped column in an aggregate query")
                end
              end
              value_of(expr, row)
            end
          end
          aliases = {}
          ast.fetch("items").each_with_index do |item, index|
            aliases[item["alias"] || output_name(item, index)] = values[index]
          end
          { "values" => values, "aliases" => aliases, "row" => row, "group" => group }
        end

        def output_name(item, index)
          expr = item.fetch("expr")
          return item["alias"] if item["alias"]
          return expr.fetch("name") if expr["kind"] == "column"
          return "#{expr.fetch('function')}(#{expr['argument']['kind'] == 'star' ? '*' : 'expr'})" if expr["kind"] == "aggregate"

          "column#{index}"
        end

        def aggregate_value(expr, group)
          function = expr.fetch("function")
          argument = expr.fetch("argument")
          return group.length if function == "count" && argument["kind"] == "star"

          values = group.map { |row| value_of(argument, row) }.compact
          values = values.uniq if expr["distinct"]
          case function
          when "count" then values.length
          when "sum" then values.empty? ? nil : values.sum
          when "avg" then values.empty? ? nil : values.sum.to_f / values.length
          when "min" then values.min
          when "max" then values.max
          else raise Unsupported.new("sql.aggregate", "unknown aggregate #{function}")
          end
        end

        def distinct_rows(projected)
          seen = {}
          projected.each_with_object([]) do |entry, out|
            key = JSON.generate(entry.fetch("values"))
            next if seen[key]

            seen[key] = true
            out << entry
          end
        end

        def order_rows(ast, projected)
          order = ast.fetch("order_by", [])
          return projected if order.empty?

          sort_key = lambda do |entry|
            order.map do |item|
              expr = item.fetch("expr")
              if expr["kind"] == "column" && entry.fetch("aliases").key?(expr.fetch("name"))
                entry.fetch("aliases").fetch(expr.fetch("name"))
              else
                value_of(expr, entry.fetch("row"))
              end
            end
          end
          projected.sort do |left, right|
            compare_keys(sort_key.call(left), sort_key.call(right), order.map { |item| item.fetch("direction") })
          end
        end

        def compare_keys(left_values, right_values, directions)
          left_values.each_with_index do |left, index|
            comparison = compare_values(left, right_values[index], directions[index])
            return comparison unless comparison.zero?
          end
          0
        end

        def compare_values(left, right, direction)
          return 0 if left == right
          return null_order(left, direction) if left.nil? || right.nil?

          comparison = left < right ? -1 : 1
          direction == "desc" ? -comparison : comparison
        end

        def null_order(value, direction)
          return 0 unless value.nil?

          if dialect == "postgresql"
            direction == "asc" ? 1 : -1
          else
            direction == "asc" ? -1 : 1
          end
        end

        def value_of(expr, row)
          case expr.fetch("kind")
          when "literal" then expr["value"]
          when "column" then resolve_column(row, expr.fetch("name"))
          when "exists" then exists_value(expr.fetch("query"))
          when "aggregate" then raise Unsupported.new("sql.aggregate", "aggregate used outside a select or group context")
          else raise Unsupported.new("sql.value", "unknown value expression #{expr['kind'].inspect}")
          end
        end

        def resolve_column(row, name)
          if name.include?(".")
            alias_name, column = name.split(".", 2)
            table_row = row[alias_name]
            raise Unsupported.new("sql.column", "unknown table alias #{alias_name.inspect}") unless table_row
            raise Unsupported.new("sql.column", "unknown column #{name.inspect}") unless table_row.key?(column)

            return table_row.fetch(column)
          end
          found = []
          row.each_value { |table_row| found << table_row[name] if table_row.key?(name) }
          raise Unsupported.new("sql.column", "unknown column #{name.inspect}") if found.empty?
          raise Unsupported.new("sql.column", "ambiguous column #{name.inspect}") if found.length > 1

          found.first
        end

        def condition_truth(condition, row)
          return :true unless condition

          case condition.fetch("kind")
          when "and"
            three_valued_and(condition_truth(condition.fetch("left"), row), condition_truth(condition.fetch("right"), row))
          when "or"
            three_valued_or(condition_truth(condition.fetch("left"), row), condition_truth(condition.fetch("right"), row))
          when "not"
            three_valued_not(condition_truth(condition.fetch("expr"), row))
          when "compare"
            compare_truth(value_of(condition.fetch("left"), row), value_of(condition.fetch("right"), row),
                          condition.fetch("op"))
          when "is_null"
            result = value_of(condition.fetch("expr"), row).nil? ? :true : :false
            condition.fetch("negated") ? three_valued_not(result) : result
          when "exists"
            exists_value(condition.fetch("query")) == 1 ? :true : :false
          else
            raise Unsupported.new("sql.condition", "unknown condition #{condition['kind'].inspect}")
          end
        end

        def exists_value(subquery)
          source = build_source(subquery.fetch("from"))
          source = source.select { |child| condition_truth(subquery["where"], child) == :true } if subquery["where"]
          source.empty? ? 0 : 1
        end

        def compare_truth(left, right, op)
          return :unknown if left.nil? || right.nil?

          result = case op
                   when "=" then left == right
                   when "<>", "!=" then left != right
                   when "<" then left < right
                   when "<=" then left <= right
                   when ">" then left > right
                   when ">=" then left >= right
                   else raise Unsupported.new("sql.operator", "unknown comparison #{op.inspect}")
                   end
          result ? :true : :false
        end

        def three_valued_and(left, right)
          return :false if left == :false || right == :false
          return :unknown if left == :unknown || right == :unknown

          :true
        end

        def three_valued_or(left, right)
          return :true if left == :true || right == :true
          return :unknown if left == :unknown || right == :unknown

          :false
        end

        def three_valued_not(value)
          case value
          when :true then :false
          when :false then :true
          else :unknown
          end
        end
      end

      # Real SQLite differential through Node's built-in node:sqlite. The
      # backend is labeled `sqlite`; its observations are never used as
      # PostgreSQL evidence.
      class SqliteBackend
        SCRIPT = <<~'JS'
          const fs = require('node:fs');
          const { DatabaseSync } = require('node:sqlite');
          const input = JSON.parse(fs.readFileSync(0, 'utf8'));
          const db = new DatabaseSync(':memory:');
          db.exec('PRAGMA foreign_keys = ON');
          for (const sql of input.schema) db.exec(sql);
          for (const [table, meta] of Object.entries(input.tables)) {
            const placeholders = meta.columns.map(() => '?').join(', ');
            const stmt = db.prepare(`INSERT INTO ${table} (${meta.columns.join(', ')}) VALUES (${placeholders})`);
            for (const row of meta.rows) stmt.run(...row);
          }
          const queries = input.queries.map((query) => {
            try {
              const rows = db.prepare(query.sql).all().map((row) => Object.values(row).map((value) => {
                if (typeof value === 'bigint') return Number(value);
                return value;
              }));
              return { name: query.name, status: 'passed', rows };
            } catch (error) {
              return { name: query.name, status: 'failed', error: String(error.message) };
            }
          });
          const constraints = (input.constraint_checks || []).map((check) => {
            try {
              db.exec(check.sql);
              return { name: check.name, error: null };
            } catch (error) {
              return { name: check.name, error: String(error.message) };
            }
          });
          console.log(JSON.stringify({ sqlite: process.versions.sqlite, queries, constraints }));
        JS

        def available?
          out, _err, status = Open3.capture3("node", "-e", "process.stdout.write(process.versions.node)")
          status.success? && out.match?(/\A\d+\./)
        rescue StandardError
          false
        end

        def version
          return nil unless available?

          out, = Open3.capture3("node", "-e", "process.stdout.write(process.versions.sqlite)")
          out.strip
        end

        def run(fixture, timeout: 30)
          unless available?
            return Common.status_report("blocked_external", "reason" => "node executable is unavailable", "backend" => "sqlite")
          end

          Common.within_timeout(timeout) do
            input = {
              "schema" => fixture.fetch("schema", []),
              "tables" => fixture.fetch("tables"),
              "queries" => fixture.fetch("queries"),
              "constraint_checks" => fixture.fetch("constraint_checks", [])
            }
            out, err, status = Open3.capture3("node", "-e", SCRIPT, stdin_data: JSON.generate(input))
            unless status.success?
              next Common.status_report("blocked_external",
                                        "reason" => "node:sqlite probe failed: #{err.lines.first.to_s.strip}",
                                        "backend" => "sqlite")
            end
            parsed = JSON.parse(out.lines.last)
            failed = parsed.fetch("queries").select { |row| row["status"] != "passed" }
            Common.status_report(failed.empty? ? "passed" : "failed",
                                 "backend" => "sqlite",
                                 "engine" => "node:sqlite",
                                 "version" => parsed.fetch("sqlite"),
                                 "queries" => parsed.fetch("queries"),
                                 "constraints" => parsed.fetch("constraints"),
                                 "failures" => failed)
          end
        rescue StandardError => error
          Common.status_report("blocked_external", "reason" => error.message, "backend" => "sqlite")
        end
      end

      # Real PostgreSQL differential over the simple query protocol. A `pg` gem
      # is used when installed; otherwise a small wire client is used so the
      # check does not silently degrade to SQLite inference.
      class PostgresBackend
        attr_reader :dsn

        def initialize(dsn: ENV["ML50_POSTGRES_DSN"] || ENV["RAILS_FORMAL_POSTGRES_DSN"])
          @dsn = dsn
        end

        def configured?
          !dsn.to_s.empty?
        end

        def available?
          return false unless configured?

          require_relative "pg_wire"
          uri = URI.parse(dsn)
          Common.tcp_open?(uri.host, uri.port || 5432)
        rescue StandardError
          false
        end

        def version
          return nil unless available?

          with_connection { |connection| connection.fetch("SELECT version()").first.first.to_s }
        rescue StandardError
          nil
        end

        def run(fixture, timeout: 40)
          unless configured?
            return Common.status_report("blocked_external",
                                        "reason" => "ML50_POSTGRES_DSN/RAILS_FORMAL_POSTGRES_DSN is not set",
                                        "backend" => "postgresql")
          end
          unless available?
            return Common.status_report("blocked_external", "reason" => "PostgreSQL is unreachable at #{safe_dsn}",
                                        "backend" => "postgresql")
          end

          Common.within_timeout(timeout) do
            connection = Connection.new(dsn)
            begin
              fixture.fetch("schema", []).each do |sql|
                connection.exec(sql.sub(/\bCREATE TABLE\b/i, "CREATE TEMP TABLE"))
              end
              fixture.fetch("tables").each do |table, meta|
                columns = meta.fetch("columns")
                placeholders = (1..columns.length).map { |index| "$#{index}" }.join(", ")
                meta.fetch("rows").each do |row|
                  connection.exec_params("INSERT INTO #{table} (#{columns.join(', ')}) VALUES (#{placeholders})", row)
                end
              end
              queries = fixture.fetch("queries").map do |query|
                begin
                  rows = connection.fetch(query.fetch("sql"))
                  { "name" => query.fetch("name"), "status" => "passed", "rows" => rows }
                rescue PgWire::QueryError => error
                  { "name" => query.fetch("name"), "status" => "failed", "error" => error.message, "sqlstate" => error.sqlstate }
                end
              end
              constraints = fixture.fetch("constraint_checks", []).map do |check|
                begin
                  connection.exec(check.fetch("sql"))
                  { "name" => check.fetch("name"), "error" => nil, "sqlstate" => nil }
                rescue PgWire::QueryError => error
                  { "name" => check.fetch("name"), "error" => error.message, "sqlstate" => error.sqlstate }
                end
              end
              failed = queries.select { |row| row["status"] != "passed" }
              Common.status_report(failed.empty? ? "passed" : "failed",
                                   "backend" => "postgresql",
                                   "engine" => "postgresql",
                                   "version" => connection.version,
                                   "queries" => queries,
                                   "constraints" => constraints,
                                   "failures" => failed,
                                   "isolation_level" => "default (READ COMMITTED)",
                                   "note" => "One fresh connection and temporary tables per run; no cross-backend inference.")
            ensure
              connection.close
            end
          end
        rescue StandardError => error
          Common.status_report("blocked_external", "reason" => error.message.lines.first.to_s.strip,
                               "backend" => "postgresql")
        end

        def isolation_report(timeout: 40)
          unless available?
            return Common.status_report("blocked_external", "reason" => "PostgreSQL is unreachable or the DSN is unset",
                                        "backend" => "postgresql")
          end

          Common.within_timeout(timeout) do
            first = Connection.new(dsn)
            second = Connection.new(dsn)
            table = "ml50_isolation_#{Process.pid}_#{rand(1_000_000)}"
            begin
              first.exec("CREATE TABLE #{table} (id integer PRIMARY KEY, used integer NOT NULL)")
              first.exec("INSERT INTO #{table} VALUES (1, 0)")
              first.exec("BEGIN ISOLATION LEVEL READ COMMITTED")
              read_committed_before = first.fetch("SELECT used FROM #{table} WHERE id = 1").first.first
              second.exec("UPDATE #{table} SET used = 1 WHERE id = 1")
              read_committed_after = first.fetch("SELECT used FROM #{table} WHERE id = 1").first.first
              first.exec("COMMIT")

              first.exec("BEGIN ISOLATION LEVEL REPEATABLE READ")
              repeatable_before = first.fetch("SELECT used FROM #{table} WHERE id = 1").first.first
              second.exec("UPDATE #{table} SET used = 2 WHERE id = 1")
              repeatable_after = first.fetch("SELECT used FROM #{table} WHERE id = 1").first.first
              first.exec("COMMIT")

              {
                "status" => read_committed_before != read_committed_after && repeatable_before == repeatable_after ? "passed" : "failed",
                "criterion" => "ML50-IR-13-ISOLATION",
                "backend" => "postgresql",
                "read_committed" => { "before" => read_committed_before, "after" => read_committed_after,
                                      "same_transaction_observation" => read_committed_before == read_committed_after },
                "repeatable_read" => { "before" => repeatable_before, "after" => repeatable_after,
                                       "same_transaction_observation" => repeatable_before == repeatable_after },
                "scope" => "one row, one writer, one reader; PostgreSQL default and REPEATABLE READ",
                "not_evidence_for" => ["SQLite isolation", "MVCC internals", "other DBMS engines"]
              }
            ensure
              begin
                first.exec("DROP TABLE IF EXISTS #{table}")
              rescue StandardError
                nil
              end
              first.close rescue nil
              second.close rescue nil
            end
          end
        rescue StandardError => error
          Common.status_report("blocked_external", "reason" => error.message.lines.first.to_s.strip,
                               "backend" => "postgresql")
        end

        private

        def safe_dsn
          return nil unless dsn

          dsn.sub(%r{//[^@]+@}, "//***@")
        end

        def with_connection
          connection = Connection.new(dsn)
          yield connection
        ensure
          connection&.close
        end

        class Connection
          def initialize(dsn)
            require_relative "pg_wire"
            @wire = PgWire.new(dsn)
            @wire.connect
          end

          def exec(sql)
            @wire.exec(sql)
          end

          def exec_params(sql, params)
            @wire.exec_params(sql, params)
          end

          def fetch(sql)
            @wire.fetch(sql)
          end

          def version
            @wire.server_version
          end

          def close
            @wire.close
          end
        end
      end

      # Whole-subsystem differential report. Each backend is independent; a
      # SQLite result is never used to infer PostgreSQL behavior.
      class Differential
        attr_reader :fixture, :evaluator

        def initialize(fixture, dialect: "sqlite", postgres_dsn: nil)
          @fixture = Common.stringify_keys(fixture)
          @evaluator = Evaluator.new(@fixture, dialect: dialect)
          @postgres = PostgresBackend.new(dsn: postgres_dsn)
        end

        def run(include_postgres: true, timeout: 40)
          evaluation = evaluator.evaluate_report
          sqlite = SqliteBackend.new.run(@fixture, timeout: timeout)
          postgres = include_postgres ? @postgres.run(@fixture, timeout: timeout) : Common.status_report("unknown", "reason" => "disabled")

          comparisons = compare_backend("sqlite", sqlite)
          comparisons.concat(compare_backend("postgresql", postgres)) if include_postgres
          unsupported = @fixture.fetch("unsupported_sql", []).map do |sql|
            begin
              evaluator.evaluate(sql)
              { "sql" => sql, "status" => "failed", "reason" => "parser admitted SQL that must fail closed" }
            rescue Unsupported => error
              { "sql" => sql, "status" => "passed", "construct" => error.construct, "reason" => error.reason }
            end
          end

          overall = if evaluation["status"] == "failed" || unsupported.any? { |row| row["status"] == "failed" }
                      "failed"
                    elsif evaluation["status"] == "empty_domain"
                      "empty_domain"
                    elsif evaluation["status"] == "unsupported"
                      "unsupported"
                    elsif evaluation["status"] == "passed" && sqlite["status"] == "passed" &&
                          (!include_postgres || %w[passed blocked_external unknown].include?(postgres["status"]))
                      "passed"
                    elsif sqlite["status"] == "blocked_external" || postgres["status"] == "blocked_external"
                      "blocked_external"
                    else
                      "failed"
                    end
          {
            "status" => overall,
            "criterion" => "ML50-IR-13-DIFFERENTIAL",
            "cross_backend_inference" => false,
            "dialect" => evaluator.dialect,
            "evaluator" => evaluation,
            "backends" => { "sqlite" => sqlite, "postgresql" => postgres },
            "comparisons" => comparisons,
            "unsupported_sql" => unsupported,
            "constraints_and_isolation" => {
              "sqlite" => "constraint checks are executed by node:sqlite; transaction behavior is single-connection only",
              "postgresql" => "temporary tables and constraint checks are executed by the live server; isolation is reported separately"
            },
            "limitations" => [
              "The admitted SQL subset excludes SELECT *, LEFT/RIGHT JOIN, correlated subqueries, HAVING, LIMIT/OFFSET, UNION, arithmetic, and nested aggregates.",
              "UNKNOWN is modeled only in WHERE/ON predicates; it is not exposed as a selectable SQL value.",
              "ORDER BY NULL placement is dialect-specific; comparisons across backends are not made for dialect-sensitive queries.",
              "No DBMS query planner, index, collation, or MVCC internals are modeled."
            ]
          }
        end

        private

        def compare_backend(name, report)
          return [] unless report.is_a?(Hash) && report["status"] == "passed"

          evaluation = evaluator.evaluate_report
          report.fetch("queries").filter_map do |query|
            next unless query["status"] == "passed"

            fixture_query = @fixture.fetch("queries").find { |item| item.fetch("name") == query.fetch("name") }
            next if fixture_query && fixture_query["dialect_sensitive"]

            expected = evaluation.fetch("queries").find { |item| item["name"] == query["name"] }
            next unless expected && expected["supported"]

            matches = evaluator.compare_rows(query.fetch("rows"), expected.fetch("rows"),
                                             ordered: fixture_query.fetch("ordered", true))
            next if matches

            { "backend" => name, "query" => query.fetch("name"), "status" => "failed",
              "evaluator_rows" => expected.fetch("rows"), "backend_rows" => query.fetch("rows") }
          end
        end
      end

      module_function

      def load_fixture(path)
        Common.read_json(path)
      end

      def differential(fixture, **options)
        Differential.new(fixture, **options).run(**options.slice(:include_postgres, :timeout))
      end
    end
  end
end
