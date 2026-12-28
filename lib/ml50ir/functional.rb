# frozen_string_literal: true

module ML50IR
  # Ruby reference implementation for ML50IR.Functional.
  module Functional
    module_function

    # Terms: [:var, n], [:lit, n], [:lam, body], [:app, f, a],
    #        [:add, a, b], [:if0, c, t, e]
    def var(n) = [:var, n]
    def lit(n) = [:lit, n]
    def lam(body) = [:lam, body]
    def app(f, a) = [:app, f, a]
    def add(a, b) = [:add, a, b]
    def if0(c, t, e) = [:if0, c, t, e]

    def shift(delta, cutoff, term)
      case term[0]
      when :var
        n = term[1]
        n < cutoff ? var(n) : var(n + delta)
      when :lit then term
      when :lam then lam(shift(delta, cutoff + 1, term[1]))
      when :app then app(shift(delta, cutoff, term[1]), shift(delta, cutoff, term[2]))
      when :add then add(shift(delta, cutoff, term[1]), shift(delta, cutoff, term[2]))
      when :if0 then if0(shift(delta, cutoff, term[1]), shift(delta, cutoff, term[2]), shift(delta, cutoff, term[3]))
      else raise "bad term #{term.inspect}"
      end
    end

    def subst(index, replacement, term)
      case term[0]
      when :var
        term[1] == index ? replacement : term
      when :lit then term
      when :lam then lam(subst(index + 1, shift(1, 0, replacement), term[1]))
      when :app then app(subst(index, replacement, term[1]), subst(index, replacement, term[2]))
      when :add then add(subst(index, replacement, term[1]), subst(index, replacement, term[2]))
      when :if0 then if0(subst(index, replacement, term[1]), subst(index, replacement, term[2]),
                        subst(index, replacement, term[3]))
      else raise "bad term #{term.inspect}"
      end
    end

    # Deliberately wrong: increments the index but never shifts the replacement.
    def naive_subst(index, replacement, term)
      case term[0]
      when :var then term[1] == index ? replacement : term
      when :lit then term
      when :lam then lam(naive_subst(index + 1, replacement, term[1]))
      when :app then app(naive_subst(index, replacement, term[1]), naive_subst(index, replacement, term[2]))
      when :add then add(naive_subst(index, replacement, term[1]), naive_subst(index, replacement, term[2]))
      when :if0 then if0(naive_subst(index, replacement, term[1]), naive_subst(index, replacement, term[2]),
                         naive_subst(index, replacement, term[3]))
      else raise "bad term #{term.inspect}"
      end
    end

    def eval_cbv(fuel, term)
      return nil if fuel.zero?

      case term[0]
      when :lit then term
      when :var then nil
      when :lam then term
      when :app
        fn = eval_cbv(fuel - 1, term[1])
        return nil unless fn && fn[0] == :lam

        arg = eval_cbv(fuel - 1, term[2])
        return nil unless arg

        eval_cbv(fuel - 1, subst(0, arg, fn[1]))
      when :add
        a = eval_cbv(fuel - 1, term[1])
        b = eval_cbv(fuel - 1, term[2])
        return nil unless a && b && a[0] == :lit && b[0] == :lit

        lit(a[1] + b[1])
      when :if0
        c = eval_cbv(fuel - 1, term[1])
        return nil unless c && c[0] == :lit

        eval_cbv(fuel - 1, c[1].zero? ? term[2] : term[3])
      end
    end

    def eval_cbn(fuel, term)
      return nil if fuel.zero?

      case term[0]
      when :lit then term
      when :var then nil
      when :lam then term
      when :app
        fn = eval_cbn(fuel - 1, term[1])
        return nil unless fn && fn[0] == :lam

        eval_cbn(fuel - 1, subst(0, term[2], fn[1]))
      when :add
        a = eval_cbn(fuel - 1, term[1])
        b = eval_cbn(fuel - 1, term[2])
        return nil unless a && b && a[0] == :lit && b[0] == :lit

        lit(a[1] + b[1])
      when :if0
        c = eval_cbn(fuel - 1, term[1])
        return nil unless c && c[0] == :lit

        eval_cbn(fuel - 1, c[1].zero? ? term[2] : term[3])
      end
    end

    def omega = app(lam(app(var(0), var(0))), lam(app(var(0), var(0))))
    def const_second = lam(lam(var(0)))
    def strategy_term = app(app(const_second, omega), lit(1))

    def is_lit1(value)
      value && value[0] == :lit && value[1] == 1
    end

    def strategy_distinguishes
      is_lit1(eval_cbn(20, strategy_term)) && eval_cbv(20, strategy_term).nil?
    end

    def capture_fixture
      subst(0, var(0), lam(lam(var(2)))) == lam(lam(var(2))) &&
        naive_subst(0, var(0), lam(lam(var(2)))) == lam(lam(var(0)))
    end

    def subst_free_fixture
      subst(0, lit(7), var(0)) == lit(7)
    end

    def subst_bound_fixture
      subst(1, lit(7), lam(var(1))) == lam(var(1))
    end

    # --- First-order logic subset ---

    def pvar(n) = { "kind" => "var", "index" => n }
    def patom(name) = { "kind" => "atom", "name" => name }
    def pcompound(name, args) = { "kind" => "compound", "name" => name, "args" => args }

    def lookup_var(subst, index)
      entry = subst.find { |pair| pair[0] == index }
      entry&.last
    end

    def walk(fuel, subst, term)
      return term if fuel.zero?

      case term["kind"]
      when "var"
        found = lookup_var(subst, term["index"])
        found ? walk(fuel - 1, subst, found) : term
      when "compound"
        pcompound(term["name"], term["args"].map { |arg| walk(fuel - 1, subst, arg) })
      else
        term
      end
    end

    def occurs(index, term)
      case term["kind"]
      when "var" then term["index"] == index
      when "compound" then term["args"].any? { |arg| occurs(index, arg) }
      else false
      end
    end

    def compose(s2, s1)
      s1.map { |pair| [pair[0], walk(16, s2, pair[1])] } + s2
    end

    def apply_subst(subst, term)
      walk(16, subst, term)
    end

    def unify(fuel, left, right)
      return nil if fuel.zero?

      if left["kind"] == "var"
        index = left["index"]
        return nil if occurs(index, right)

        return [[index, right]]
      end
      if right["kind"] == "var"
        index = right["index"]
        return nil if occurs(index, left)

        return [[index, left]]
      end

      if left["kind"] == "atom" && right["kind"] == "atom"
        return left["name"] == right["name"] ? [] : nil
      end
      if left["kind"] == "compound" && right["kind"] == "compound"
        return nil unless left["name"] == right["name"] && left["args"].length == right["args"].length

        return unify_list(fuel - 1, left["args"], right["args"])
      end

      nil
    end

    def unify_list(fuel, lefts, rights)
      return nil if fuel.zero?
      return [] if lefts.empty? && rights.empty?
      return nil if lefts.empty? || rights.empty?

      s1 = unify(fuel - 1, lefts.first, rights.first)
      return nil unless s1

      s2 = unify_list(fuel - 1, lefts.drop(1).map { |t| walk(16, s1, t) },
                      rights.drop(1).map { |t| walk(16, s1, t) })
      return nil unless s2

      compose(s2, s1)
    end

    def freshen(base, term)
      case term["kind"]
      when "var" then pvar(term["index"] + base)
      when "atom" then term
      when "compound" then pcompound(term["name"], term["args"].map { |arg| freshen(base, arg) })
      else term
      end
    end

    def answer_name(subst, index)
      case apply_subst(subst, pvar(index))
      when ->(t) { t["kind"] == "atom" } then apply_subst(subst, pvar(index))["name"]
      when ->(t) { t["kind"] == "compound" } then apply_subst(subst, pvar(index))["name"]
      else "?"
      end
    end

    def expand(program, state)
      return [] if state[:goals].empty?

      goal = state[:goals].first
      rest_goals = state[:goals].drop(1)
      program["clauses"].each_with_index.flat_map do |clause, index|
        base = 1000 + state[:depth] * 32 + index * 4
        head = freshen(base, clause["head"])
        body = clause["body"].map { |term| freshen(base, term) }
        s1 = unify(40, apply_subst(state[:subst], goal), head)
        next [] unless s1

        [{ goals: body + rest_goals, subst: compose(s1, state[:subst]), depth: state[:depth] + 1 }]
      end
    end

    def solve(program, query, fuel)
      stack = [{ goals: query, subst: [], depth: 0 }]
      solutions = []
      remaining = fuel
      loop do
        if remaining.zero?
          return { "solutions" => solutions, "exhausted" => !stack.empty? }
        end
        return { "solutions" => solutions, "exhausted" => false } if stack.empty?

        state = stack.shift
        remaining -= 1
        if state[:goals].empty?
          solutions << state[:subst]
        else
          stack = expand(program, state) + stack
        end
      end
    end

    def solution_names(outcome, index)
      outcome["solutions"].map { |subst| answer_name(subst, index) }
    end

    def clause(head, body) = { "head" => head, "body" => body }

    def p_a
      { "clauses" => [clause(pcompound("p", [patom("a")]), []),
                      clause(pcompound("p", [patom("b")]), [])] }
    end

    def p_b
      { "clauses" => [clause(pcompound("p", [patom("b")]), []),
                      clause(pcompound("p", [patom("a")]), [])] }
    end

    def query_p = [pcompound("p", [pvar(0)])]
    def loop_program = { "clauses" => [clause(patom("loop"), [patom("loop")])] }

    def occurrences_check
      unify(20, pvar(0), pcompound("f", [pvar(0)])).nil?
    end

    def atom_same
      !unify(4, patom("p"), patom("p")).nil?
    end

    def atom_distinct
      unify(4, patom("p"), patom("q")).nil?
    end

    def solution_order_a = solution_names(solve(p_a, query_p, 20), 0) == %w[a b]
    def solution_order_b = solution_names(solve(p_b, query_p, 20), 0) == %w[b a]
    def solution_order_differs
      solution_names(solve(p_a, query_p, 20), 0) != solution_names(solve(p_b, query_p, 20), 0)
    end
    def loop_exhausts = solve(loop_program, [patom("loop")], 5)["exhausted"]
    def missing_complete_empty
      out = solve(p_a, [patom("missing")], 20)
      out["solutions"].empty? && !out["exhausted"]
    end

    # --- lowering contract ---

    def lowering_allowed(source, target)
      source == target
    end

    def lowering_allowed_with_thunks(source, target, thunks)
      return true if source == target
      return thunks if source == :lazy && target == :eager

      false
    end

    # Native Prolog/Haskell are only claimed when the probes are present.
    def native_status(toolchain)
      swipl = toolchain.dig("swipl", "available")
      ghc = toolchain.dig("ghc", "available") && toolchain.dig("runghc", "available")
      return { "status" => "verified", "detail" => "swipl and runghc present" } if swipl && ghc

      missing = []
      missing << "swipl" unless swipl
      missing << "ghc/runghc" unless ghc
      { "status" => "blocked", "reason" => "native toolchain absent: #{missing.join(', ')}",
        "detail" => "no Prolog/Haskell differential was executed" }
    end
  end
end
