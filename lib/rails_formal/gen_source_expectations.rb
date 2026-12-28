# frozen_string_literal: true
require "prism"
require_relative "gen_audit"
require_relative "gen_source_arithmetic"

module RailsFormal
  class GenSourceExpectations < Prism::Visitor
    attr_reader :sites

    def initialize
      @sites = []
      @expressions = {}
    end

    def scan(tree,path,source)
      @path = path
      @sha = Digest::SHA256.hexdigest(source)
      @bindings = {}
      @targets = {}
      visit(tree)
    end

    def visit_call_node(node)
      previous = @bindings
      if %i[describe context feature fdescribe fcontext xdescribe xcontext].include?(node.name) &&
         (!node.receiver || node.receiver.slice == "RSpec") && Prism::BlockNode === node.block
        @bindings = group_bindings(node)
      end
      target = node.receiver
      if Prism::CallNode === target && %i[expect is_expected].include?(target.name)
        @targets[target.object_id] = node
      end
      if %i[expect is_expected].include?(node.name)
        site = {"path"=>@path,"sha256_source"=>@sha,"line"=>node.location.start_line,
                "column"=>node.location.start_column,"status"=>"unknown"}
        sites << site
        extract(site,node,@targets[node.object_id])
      end
      super
    ensure
      @bindings = previous
    end

    def group_bindings(node)
      bindings = @bindings.dup
      body = node.block.body
      return {} unless Prism::StatementsNode === body
      body.body.each do |decl|
        next unless Prism::CallNode === decl && !decl.receiver
        next unless %i[let let! subject subject!].include?(decl.name)
        subject = %i[subject subject!].include?(decl.name)
        args = decl.arguments&.arguments || []
        name = if subject && args.empty?
                 :subject
               elsif args.one? && Prism::SymbolNode === args.first
                 args.first.unescaped.to_sym
               else
                 return {}
               end
        block = decl.block
        expr = if Prism::BlockNode === block && !block.parameters &&
                  Prism::StatementsNode === block.body && block.body.body.one?
                 block.body.body.first
               end
        bindings[name] = expr
        bindings[:subject] = expr if subject
      end
      bindings
    end

    def integer_input(node, seen = [], work = [0], depth = 0)
      return nil if depth >= 96

      work[0] += 1
      return nil if work[0] > 512

      case node
      when Prism::IntegerNode
        value = node.value
        value.bit_length <= 4096 ? value : nil
      when Prism::ParenthesesNode
        return unless Prism::StatementsNode === node.body && node.body.body.one?
        integer_input(node.body.body.first, seen, work, depth + 1)
      when Prism::CallNode
        return nil if node.safe_navigation? || node.block

        args = node.arguments&.arguments || []
        unless node.receiver
          return unless args.empty? && seen.size < 64 && !seen.include?(node.name)
          return integer_input(@bindings[node.name], seen + [node.name], work, depth + 1)
        end

        left = integer_input(node.receiver, seen, work, depth + 1)
        return unless left
        if args.empty?
          return left if node.name == :+@
          return -left if node.name == :-@ && (-left).bit_length <= 4096
          return
        end
        return unless args.one?
        right = integer_input(args.first, seen, work, depth + 1)
        return unless right
        value = case node.name
                when :+ then left + right
                when :- then left - right
                when :* then left * right
                when :/ then left / right unless right.zero?
                when :% then left % right unless right.zero?
                end
        value if value && value.bit_length <= 4096
      end
    end

    def extract(site,node,outer)
      site["reason"] = "unsupported_expectation"
      return unless outer && %i[to not_to to_not].include?(outer.name) && !node.receiver
      return if node.block || outer.block || outer.safe_navigation?
      return unless outer.arguments&.arguments&.one?
      matcher = outer.arguments.arguments.first
      return unless Prism::CallNode === matcher && !matcher.receiver && !matcher.block
      actual = if node.name == :is_expected && !node.arguments
                 @bindings[:subject]
               elsif node.name == :expect && node.arguments&.arguments&.one?
                 node.arguments.arguments.first
               end
      nodes = [actual, *matcher.arguments&.arguments]
      inputs = nodes.map { |arg| integer_input(arg) }
      return unless inputs.all?(Integer)
      @expressions[site.object_id] = [nodes, @bindings]
      site.delete("reason")
      site.merge!("name"=>matcher.name.to_s,"inputs"=>inputs,"expected"=>outer.name == :to)
    end

    def arithmetic_source
      return if sites.empty?
      claims = sites.each_with_index.map do |site,i|
        nodes,bindings = @expressions[site.object_id]
        return unless nodes && site["inputs"]
        claim = GenSourceArithmetic.claim(i,nodes,bindings,site["inputs"])
        return unless claim
        claim
      end
      GenSourceArithmetic::PRELUDE + claims.join("\n")
    end

    def check(rows,certificates,dir)
      groups = Hash.new { |h,k| h[k] = [] }
      sites.each_with_index do |site,i|
        site["status"] = "unknown"
        next if site["reason"]
        nodes,bindings = @expressions[site.object_id]
        inputs = site["inputs"]
        arithmetic = GenSourceArithmetic.claim(i,nodes,bindings,inputs) if nodes && Array === inputs
        unless arithmetic
          site["reason"] = "unreplayable_input"
          next
        end
        ids = rows.each_index.select { |j| rows[j]["name"] == site["name"] }
        unless ids.one?
          site["reason"] = "missing_or_ambiguous_matcher"
          next
        end
        id = ids.first
        row = rows[id]
        law = row["law"] || row["model_law"]
        unless row["status"] == "proved" && law && law["status"] == "proved" &&
               site["inputs"].size == row.fetch("captures").size+1
          site["reason"] = "unverified_matcher_or_arity"
          next
        end
        groups[id] << [i,site,arithmetic]
      end
      proofs = groups.map do |id,entries|
        law = rows[id]["law"] || rows[id]["model_law"]
        source = File.binread(File.join(dir,law.fetch("file")))
        unless Digest::SHA256.hexdigest(source) == law.fetch("sha256") && source.start_with?(certificates.fetch(id).b)
          next {"status"=>"unknown","reason"=>"law_source_mismatch"}
        end
        claims = entries.map do |i,site,arithmetic|
          args = site["inputs"].map { |v| "(#{v})" }.join(" ")
          arithmetic + <<~LEAN
            theorem sourceExpectation#{i} :
                nestedModel #{args} = some #{site["expected"]} := by
              rw [inferredUniversal]
              decide
          LEAN
        end
        proof = GenAudit.verify(dir,"source_expectations_#{id}.lean",source+"\n"+GenSourceArithmetic::PRELUDE.b+claims.join("\n").b)
        entries.each { |_,site| site.merge!("matcher_id"=>id,"status"=>proof["status"]) }
        proof
      rescue SystemCallError
        {"status"=>"unknown","reason"=>"law_artifact_unavailable"}
      end
      status = if proofs.any? { |p| p["status"]=="blocked" }
                 "blocked"
               elsif !sites.empty? && sites.all? { |s| s["status"]=="proved" }
                 "proved"
               else
                 "unknown"
               end
      {"scope"=>"scoped_integer_expectations","status"=>status,"sites"=>sites,"proofs"=>proofs}
    end
  end
end
