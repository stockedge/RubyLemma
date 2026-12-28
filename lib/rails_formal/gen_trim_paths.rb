# frozen_string_literal: true

require_relative "gen_guard_source"
require_relative "gen_trim_chain"

module RailsFormal
  class GenTrimPaths < GenGuardSource
    def build(site, units, trace, links)
      catch(:unsupported) do
        base = GenTrimChain.certificate(trace, links, site, units)
        reject unless base

        reject unless @method.body
        reject unless @method.body.body.last.equal?(@call)
        reject unless @call.receiver.nil?
        reject unless @call.name == :eval
        reject unless @call.arguments&.arguments&.one?
        reject if @call.block
        reject unless @method.parameters.compact_child_nodes == @method.parameters.requireds
        @inputs = {}
        @params = @method.parameters.requireds.map(&:name)
        @locals = {}
        @fuel = 1024

        @method.body.body[0...-1].each do |stmt|
          reject unless Prism::LocalVariableWriteNode === stmt && stmt.depth.zero?
          bind(stmt.name, values(stmt.value))
        end

        rows = values(@call.arguments.arguments.first)
        ids = site.fetch("candidates")
        groups = site.fetch("candidate_guards")
        reject if site["truncated"] || ids.empty? || ids.size != groups.size
        reject unless ids.uniq.size == ids.size

        hashes = ids.map { |i| units.fetch(i).fetch("sha256") }
        reject unless hashes.uniq.size == hashes.size
        outputs = ids.map { |i| @candidate_bytes.fetch(i) }
        reject unless outputs.map { |v| Digest::SHA256.hexdigest(v) } == hashes

        guards = groups.map do |group|
          fold("Or", group.map do |guard|
            fold("And", guard.map do |key, value|
              name, bound = key.split(" < ", 2)
              reject unless [true, false].include?(value) && (!bound || /\A-?\d{1,310}\z/.match?(bound))
              tree = GenGuardProjection.tree(name)
              reject unless tree && (bound || String === tree)
              translated = GenGuardProjection.lean(tree) do |input|
                var = @inputs.fetch(input) { reject }
                reject unless var.first == (bound ? :int : :bool)
                var.last
              end
              term = bound ? "(#{translated} < (#{bound} : Int))" : "(#{translated} = true)"
              value ? term : "(Not #{term})"
            end)
          end)
        end

        params = @inputs.values.map do |type, id|
          "(#{id} : #{type == :int ? 'Int' : 'Bool'})"
        end.join(" ")
        cases = @inputs.values.filter_map { |type, id| "cases #{id} <;> " if type == :bool }
        reject if cases.size > 5 || rows.empty?

        paths = []
        proofs = rows.each_with_index.map do |(path, text, lean_expression, _), index|
          match = outputs.index(text.b)
          unless match
            next "theorem trimImpossible#{index} #{params} : Not #{path} := by\n  #{cases.join}simp <;> omega"
          end

          selected = fold("And", guards.each_with_index.map { |g, j| j == match ? g : "(Not #{g})" })
          paths << path
          "theorem trimPath#{index} #{params} : #{path} → (#{selected} ∧ #{lean_expression} = (#{text.codepoints.inspect} : List Nat)) := by\n  intro h\n  constructor\n  · #{cases.join}simp_all <;> omega\n  · decide"
        end

        coverage = fold("Or", paths)
        cover = "theorem pathsCover #{params} : #{coverage} := by\n  #{cases.join}simp <;> omega\n"
        certificate = <<~LEAN
          #{base}

          #{proofs.join("\n\n")}

          #{cover}
        LEAN
        certificate if certificate.bytesize <= 524_288
      end
    rescue StandardError
      nil
    end

    private

    def literal(text)
      reject unless String === text && text.valid_encoding? &&
        [Encoding::UTF_8, Encoding::US_ASCII].include?(text.encoding) &&
        text.bytesize <= 512
      "(#{text.codepoints.inspect} : List Nat)"
    end

    def values(node)
      reject if Prism::IntegerNode === node
      return super unless Prism::CallNode === node &&
        %i[strip lstrip rstrip chop chomp delete_prefix delete_suffix].include?(node.name)

      reject if node.safe_navigation? || node.block || node.arguments&.arguments&.size.to_i > 1
      tick
      left = values(node.receiver)
      args = node.arguments&.arguments || []
      reject if %i[delete_prefix delete_suffix].include?(node.name) && args.empty?
      reject if %i[strip lstrip rstrip chop].include?(node.name) && !args.empty?
      if args.empty?
        default_string = node.name == :chomp ? "\n" : ""
        right = [["True",default_string,literal(default_string)]]
      else
        right = values(args.first)
      end
      reject if left.size * right.size > 32

      op_index = %i[strip lstrip rstrip chop chomp delete_prefix delete_suffix].index(node.name)
      source = "(EvalTrim.applyTrim #{op_index} #{expression(left)} #{expression(right)})"
      left.product(right).map do |(p,text,l),(q,pattern,r)|
        reject unless String === text && String === pattern
        output = case node.name
        when :chomp then text.chomp(pattern)
        when :delete_prefix then text.delete_prefix(pattern)
        when :delete_suffix then text.delete_suffix(pattern)
        when :strip then text.strip
        when :lstrip then text.lstrip
        when :rstrip then text.rstrip
        when :chop then text.chop
        end
        ["(And #{p} #{q})",output,"(EvalTrim.applyTrim #{op_index} #{l} #{r})",source]
      end
    end
  end
end
