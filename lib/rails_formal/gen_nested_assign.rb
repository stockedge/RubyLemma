# frozen_string_literal: true
require_relative "gen_audit"

module RailsFormal
  module GenNestedAssign
    module_function

    # Parse only parameter/local reads. Never run application code.
    def variable(node, env)
      raise ArgumentError unless Prism::LocalVariableReadNode === node && node.depth.zero?
      env.fetch(node.name)
    end

    def distribute(target, value, env, updates)
      raise ArgumentError unless Prism::ArrayNode === value && !target.rest && target.rights.empty?
      raise ArgumentError unless target.lefts.size.between?(2,32) && target.lefts.size == value.elements.size
      target.lefts.zip(value.elements).each do |left, right|
        if Prism::MultiTargetNode === left
          distribute(left, right, env, updates)
        else
          raise ArgumentError unless Prism::LocalVariableTargetNode === left && left.depth.zero?
          raise ArgumentError if updates.key?(left.name)
          updates[left.name] = variable(right, env)
        end
      end
    end

    def decode(seq, width)
      seq[13].filter_map do |ins|
        next if Integer === ins || (Symbol === ins && ins.to_s.start_with?("RUBY_EVENT_"))
        case ins
        in [:getlocal_WC_0 | :setlocal_WC_0, Integer => slot] if slot.between?(3,width+2)
          ".#{ins.first == :getlocal_WC_0 ? 'read' : 'write'} #{width+2-slot}"
        in [:newarray, Integer => count] if count.between?(1,32)
          ".pack #{count}"
        in [:expandarray, Integer => count, 0] if count.between?(2,32)
          ".expand #{count}"
        in [:opt_reverse, Integer => count] if count.between?(2,32)
          ".rev #{count}"
        in [:swap] then ".rev 2"
        in [:leave] then ".leave"
        else raise ArgumentError
        end
      end
    end

    def certificate(source, compiled)
      parsed = Prism.parse(source)
      raise ArgumentError unless parsed.success? && parsed.value.statements.body.one?
      node = parsed.value.statements.body.first
      raise ArgumentError unless Prism::DefNode === node && !node.receiver && Prism::StatementsNode === node.body
      params = node.parameters
      raise ArgumentError unless params && params.requireds == params.compact_child_nodes &&
        params.requireds.all?(Prism::RequiredParameterNode) && params.requireds.size.between?(1,32)
      names = params.requireds.map(&:name)
      raise ArgumentError unless names.uniq == names && node.locals.take(names.size) == names
      statements = node.body.body
      raise ArgumentError unless statements.size.between?(2,33) && node.locals.size <= 64
      env = names.each_with_index.to_h { |name, i| [name,".atom x#{i}"] }
      initial = node.locals.map { |name| env.key?(name) ? "some (#{env[name]})" : "none" }
      statements[0...-1].each do |stmt|
        raise ArgumentError unless Prism::MultiWriteNode === stmt
        updates = {}
        distribute(stmt, stmt.value, env, updates)
        env.merge!(updates)
      end
      result = statements.last
      raise ArgumentError unless Prism::ArrayNode === result && result.elements.size.between?(1,32)
      returned = result.elements.map { |node| variable(node, env) }
      final = node.locals.map { |name| "some (#{env.fetch(name)})" }

      top = (compiled || RubyVM::InstructionSequence.compile(source)).to_a
      definitions = top[13].grep(Array).select { |i| i.first == :definemethod }
      raise ArgumentError unless definitions.one? && definitions.first[1] == node.name
      seq = definitions.first.fetch(2)
      raise ArgumentError unless seq[9] == :method && seq[10] == node.locals &&
        seq[11] == {lead_num: names.size} && seq[12].empty? && seq[4][:local_size] == node.locals.size
      ops = decode(seq, node.locals.size)
      args = names.each_index.map { |i| "x#{i}" }.join(" ")
      GenAudit.base("GenNestedAssign") + <<~LEAN

        open NestedAssign
        set_option maxRecDepth 4096 in
        theorem nestedTranslation (#{args} : Int) :
          NestedAssign.run [#{ops.join(', ')}] [#{initial.join(', ')}] [] =
            some ([#{final.join(', ')}], .arr [#{returned.join(', ')}]) := by rfl
      LEAN
    end

    def check(source, dir, compiled: nil)
      report = {"status"=>"unknown", "whole_program"=>"unknown", "scope"=>"integer_local_destructuring",
                "sha256_source"=>Digest::SHA256.hexdigest(source)}
      text = certificate(source, compiled)
      report.merge(GenAudit.verify(dir, "nested_translation.lean", text))
    rescue ArgumentError, KeyError, IndexError, SyntaxError, SystemStackError
      report.merge("reason"=>"unsupported_shape")
    end
  end
end
