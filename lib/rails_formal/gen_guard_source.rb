# frozen_string_literal: true
require "digest"
require_relative "gen_guard_projection"
require_relative "gen_guard_ast"
require_relative "gen_guard_iseq"

module RailsFormal
  # Independent replay of a pure method prefix. Keep contradictory arms:
  # Lean must establish their impossibility, including absent output strings.
  class GenGuardSource
    def initialize(method,call,candidate_bytes,seq)
      @seq = seq
      @candidate_bytes = candidate_bytes
      @method,@call = method,call
    end

    attr_reader :selection

    def sequence
      @seq
    end

    def bytecode_certificate
      return unless @bytecode_args
      GenGuardIseq.new.certificate(@seq,@method,@call,*@bytecode_args) do |text,call|
        @selection[:replay_proof] = text
        @selection[:replay_call] = call
      end
    end

    def certificate(site,units)
      @selection = nil
      @bytecode_args = nil
      catch(:unsupported) do
        @inputs = {}
        @fuel = 1024
        reject unless @call.arguments && @call.arguments.arguments.one? && !@call.block && !@call.safe_navigation?
        reject if @call.receiver
        @params = @method.parameters.requireds.map(&:name)
        @locals = {}
        @method.body.body.each do |stmt|
          break if stmt.equal?(@call)
          if Prism::LocalVariableWriteNode === stmt
            bind(stmt.name,values(stmt.value))
          elsif Prism::IfNode === stmt && Prism::ElseNode === stmt.subsequent
            a,b = single(stmt.statements),single(stmt.subsequent.statements)
            reject unless [a,b].all?(Prism::LocalVariableWriteNode) && a.name == b.name
            bind(a.name,choice(condition(stmt.predicate),values(a.value),values(b.value)))
          else
            reject
          end
        end
        rows = values(@call.arguments.arguments.first)
        ids = site.fetch("candidates")
        groups = site.fetch("candidate_guards")
        reject if site["truncated"] || ids.empty? || ids.size != groups.size
        hashes = ids.map { |i| units.fetch(i).fetch("sha256") }
        reject unless hashes.uniq.size == hashes.size
        outputs = ids.map { |i| @candidate_bytes.fetch(i) }
        reject unless outputs.map { |v| Digest::SHA256.hexdigest(v) } == hashes
        guards = groups.map do |group|
          fold("Or",group.map do |g|
            fold("And",g.map do |k,v|
              name,n = k.split(" < ",2)
              reject unless [true,false].include?(v) && (!n || /\A-?\d{1,310}\z/.match?(n))
              tree = GenGuardProjection.tree(name)
              reject unless tree && (n || String === tree)
              value = GenGuardProjection.lean(tree) do |input|
                var = @inputs.fetch(input) { reject }
                reject unless var.first == (n ? :int : :bool)
                var.last
              end
              term = n ? "(#{value} < (#{n} : Int))" : "(#{value} = true)"
              v ? term : "(Not #{term})"
            end)
          end)
        end
        params = @inputs.values.map { |type,id| "(#{id} : #{type == :int ? 'Int' : 'Bool'})" }.join(" ")
        cases = @inputs.values.filter_map { |t,id| "cases #{id} <;> " if t == :bool }
        reject if cases.size > 5 || rows.empty?
        source = expression(rows)
        ast = GenGuardAst.new(@inputs)
        translation = ast.theorem(@method,@call,params,source)
        coverage = fold("Or",rows.map(&:first))
        cover = "theorem pathsCover #{params} : #{coverage} := by\n  #{cases.join}simp <;> omega\n"
        # After case-splitting several Bool parameters, rewriting hypotheses
        # into one another with simp_all can loop on nested path conditions.
        simplify = cases.size > 1 ? "simp at *" : "simp_all"
        proofs = rows.each_with_index.map do |(path,value,expr),i|
          reject unless String === value
          digest = Digest::SHA256.hexdigest(value)
          index = outputs.index(value.b)
          goal = index ? fold("And",guards.each_with_index.map { |g,j| j == index ? g : "(Not #{g})" }) : "False"
          bytes = index ? "theorem outputBytes#{i} : #{expr} = #{literal(outputs[index])} := by decide\n" : ""
          if index
            bytes += "theorem sourceBytes#{i} #{params} (h : #{path}) : #{source} = #{literal(outputs[index])} := by\n" \
              "  repeat\x27 first | split | exact outputBytes#{i} | (exfalso; #{cases.join}#{simplify} <;> omega)\n"
          end
          "#{bytes}-- output sha256 #{digest}, candidate #{index || :absent}\ntheorem sourceSelection#{i} #{params} : #{path} -> #{goal} := by\n  #{cases.join}simp#{source.include?(" % ") ? " [Int.mul_comm]" : ""} <;> omega\n"
        end
        labels = hashes.each_with_index.map { |h,i| "-- candidate #{i}: #{h}" }
        text = "import Std\n" + labels.join("\n") + "\n" + translation + cover + proofs.join("\n")
        reject if text.bytesize > 262144
        @bytecode_args = [@inputs,params,translation,ast.tree,cases]
        @selection = {proof:text,suffix:cover + proofs.join("\n"),tree:ast.tree,inputs:@inputs,params:params,arguments:@params,
          hashes:hashes,bytes:outputs.map { |v| literal(v) },
          paths:rows.map { |path,value,_| [path,outputs.index(value.b)] }}
        text
      end
    end

    private

    def reject
      throw :unsupported,nil
    end

    def tick
      reject if (@fuel -= 1) < 0
    end

    def bind(name,rows)
      reject if @params.include?(name) || @locals.key?(name)
      @locals[name] = rows
    end

    def single(body)
      reject unless Prism::StatementsNode === body && body.body.one?
      body.body.first
    end

    def fold(op,terms)
      return op == "And" ? "True" : "False" if terms.empty?
      terms.reduce { |a,b| "(#{op} #{a} #{b})" }
    end

    def input(node,type)
      reject unless Prism::LocalVariableReadNode === node && node.depth.zero? && @params.include?(node.name)
      t,id = @inputs[node.name.to_s] ||= [type,"v#{@inputs.size}"]
      reject unless t == type
      id
    end

    def number(node)
      tick
      return number(single(node.body)) if Prism::ParenthesesNode === node
      if Prism::CallNode === node
        if %i[succ next pred].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return "(#{number(node.receiver)} #{node.name == :pred ? '-' : '+'} (1 : Int))"
        end
        if %i[+@ -@].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          term = number(node.receiver)
          return node.name == :-@ ? "(-#{term})" : term
        end
        if node.name == :~ && !node.safe_navigation? && !node.arguments && !node.block
          return "(-#{number(node.receiver)} - (1 : Int))"
        end
        if %i[abs magnitude].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return "(Int.ofNat (Int.natAbs #{number(node.receiver)}))"
        end
        reject if node.safe_navigation? || node.block || ![:+,:-,:*,:/,:%].include?(node.name)
        reject unless node.arguments&.arguments&.one?
        if [:/,:%].include?(node.name)
          rhs = node.arguments.arguments.first
          reject unless Prism::IntegerNode === rhs && !rhs.value.zero? && rhs.value.bit_length <= 1024
          x = number(node.receiver)
          x = "(-#{x})" if rhs.value.negative?
          term = "(#{x} #{node.name} (#{rhs.value.abs} : Int))"
          return node.name == :% && rhs.value.negative? ? "(-#{term})" : term
        end
        return "(#{number(node.receiver)} #{node.name} #{number(node.arguments.arguments.first)})"
      end
      return input(node,:int) unless Prism::IntegerNode === node
      reject if node.value.bit_length > 1024
      "(#{node.value} : Int)"
    end

    def membership(x,r)
      return "(#{x} = #{number(r)})" if Prism::IntegerNode === r
      reject unless Prism::RangeNode === r
      parts = []
      parts << "(#{number(r.left)} <= #{x})" if r.left
      parts << "(#{x} #{r.exclude_end? ? '<' : '<='} #{number(r.right)})" if r.right
      fold("And",parts)
    end

    def condition(node)
      tick
      case node
      when Prism::ParenthesesNode then condition(single(node.body))
      when Prism::LocalVariableReadNode then "(#{input(node,:bool)} = true)"
      when Prism::AndNode then "(And #{condition(node.left)} #{condition(node.right)})"
      when Prism::OrNode then "(Or #{condition(node.left)} #{condition(node.right)})"
      when Prism::CallNode
        reject if node.safe_navigation? || node.block
        return "(Not #{condition(node.receiver)})" if node.name == :! && !node.arguments
        reject unless node.arguments&.arguments&.one?
        arg = node.arguments.arguments.first
        obj = node.receiver
        if %i[cover? include? member?].include?(node.name)
          obj = single(obj.body) if Prism::ParenthesesNode === obj
          return membership(number(arg),obj)
        end
        reject unless %i[< > <= >= == !=].include?(node.name)
        op = %i[== !=].include?(node.name) ? "=" : node.name
        term = "(#{number(obj)} #{op} #{number(arg)})"
        node.name == :!= ? "(Not #{term})" : term
      else reject
      end
    end

    def literal(text)
      reject if text.bytesize > 65536
      "([#{text.bytes.join(',')}] : List UInt8)"
    end

    # Keep one unexpanded expression across all rows, independently of
    # their guards and their concrete output bytes.
    def expression(rows)
      terms = rows.map { |r| r[3] || r[2] }.uniq
      reject unless terms.one? && terms.first.bytesize <= 262144
      terms.first
    end

    def choice(test,left,right)
      reject if left.size + right.size > 32
      source = "(if #{test} then #{expression(left)} else #{expression(right)})"
      left.map { |p,v,expr| ["(And #{test} #{p})",v,expr,source] } +
        right.map { |p,v,expr| ["(And (Not #{test}) #{p})",v,expr,source] }
    end

    def join(a,b)
      reject if a.size * b.size > 32
      source = "(#{expression(a)} ++ #{expression(b)})"
      a.product(b).map do |(p,x,l),(q,y,r)|
        reject unless String === x && String === y && x.bytesize + y.bytesize <= 65536
        reject if l.bytesize + r.bytesize > 262144
        ["(And #{p} #{q})",x+y,"(#{l} ++ #{r})",source]
      end
    end

    def values(node)
      tick
      case node
      when Prism::StringNode then [["True",node.unescaped,literal(node.unescaped)]]
      when Prism::IntegerNode
        reject if node.value.bit_length > 1024
        [["True",node.value,"(toString (#{node.value} : Int)).toUTF8.data.toList"]]
      when Prism::LocalVariableReadNode then @locals.fetch(node.name) { reject }
      when Prism::ParenthesesNode then values(single(node.body))
      when Prism::IfNode, Prism::UnlessNode
        alt = Prism::IfNode === node ? node.subsequent : node.else_clause
        reject unless alt
        test = condition(node.predicate)
        test = "(Not #{test})" if Prism::UnlessNode === node
        choice(test,values(single(node.statements)),values(Prism::IfNode === alt ? alt : single(alt.statements)))
      when Prism::CaseNode
        reject unless node.else_clause
        x = number(node.predicate) if node.predicate
        node.conditions.reverse_each.reduce(values(single(node.else_clause.statements))) do |other,arm|
          reject if arm.conditions.size > 32
          tests = arm.conditions.map { |t| x ? membership(x,t) : condition(t) }
          choice(fold("Or",tests),values(single(arm.statements)),other)
        end
      when Prism::InterpolatedStringNode
        node.parts.reduce([["True","",literal("")]]) do |acc,part|
          part = single(part.statements) if Prism::EmbeddedStatementsNode === part
          join(acc,values(part).map { |p,v,expr,source| [p,v.to_s,expr,source] })
        end
      when Prism::CallNode
        reject unless node.name == :+ && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        join(values(node.receiver),values(node.arguments.arguments.first))
      else reject
      end
    end
  end
end
