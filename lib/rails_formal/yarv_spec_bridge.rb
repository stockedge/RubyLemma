# frozen_string_literal: true
require_relative "yarv_generalization"
require_relative "yarv_spec_project"
require_relative "yarv_expectation_blocks"

module RailsFormal
  # Static linkage in a closed file. No Ruby from the input is evaluated.
  module YarvSpecBridge
    module_function

    def args(call)
      call.arguments&.arguments || []
    end

    def integers(call,constructor:false,env:nil)
      raise ArgumentError unless Prism::CallNode === call && (constructor || !call.receiver) && !call.block && !call.safe_navigation?
      args(call).map do |node|
        value = env ? YarvMatcherInputs.evaluate(node,env) : (node.value if Prism::IntegerNode === node)
        raise ArgumentError unless Integer === value
        value
      end
    end

    ConstructorDivisionError = Class.new(ArgumentError)

    def integer_term(term,args)
      return args.fetch(term) if Integer === term
      return term["literal"] if term.key?("literal")
      a,b = term.fetch("args").map { |t| integer_term(t,args) }
      case term.fetch("op")
      when "add" then a+b
      when "sub" then a-b
      when "mul" then a*b
      when "floorDiv", "floorMod"
        raise ConstructorDivisionError if b.zero?
        term["op"] == "floorMod" ? a.modulo(b) : a.div(b)
      else raise ArgumentError
      end
    end

    def path_key(definitions,key,args)
      return key if definitions.key?(key)
      paths = definitions.fetch("#{key}#path0").fetch("path_keys")
      matching = paths.select do |path|
        definitions.fetch(path).fetch("guards").all? do |g|
          a,b = %w[left right].map { |side| integer_term(g.fetch(side),args) }
          op = g.fetch("op").to_sym
          raise ArgumentError unless YarvConstructorFlow::CMP.value?(op)
          a.public_send(op,b) == g.fetch("take")
        end
      end
      raise ArgumentError unless matching.one?
      matching.first
    end

    def expectation(node,definitions,inside:false,history:nil)
      raise ArgumentError unless Prism::CallNode === node && !node.safe_navigation? &&
        !node.block && %i[to not_to to_not].include?(node.name) && args(node).one?
      if Prism::CallNode === node.receiver && node.receiver.block
        raise ArgumentError if inside
        return exception_expectation(node,definitions,history)
      end
      unless inside
        value = YarvValueExpectations.parse(node,definitions)
        return value if value
      end
      matcher = args(node).first
      env = YarvMatcherInputs.environment(history || [])
      actual = integers(node.receiver,env:env)
      raise ArgumentError unless node.receiver.name == :expect && actual.one?
      row = matcher_row(node,definitions,matcher,actual.first,node.name == :to,inside:inside,env:env)
      row["pre_constructor_actual"] = actual.first if row["constructor_only"]
      row[:matcher_call] = node unless inside
      row
    end

    def exception_expectation(node,definitions,history)
      target = node.receiver
      block = target.block
      error = args(node).first
      raise ArgumentError unless node.name == :to && target.name == :expect && !target.receiver &&
        !target.arguments && Prism::BlockNode === block && !block.parameters &&
        Prism::CallNode === error && !error.receiver && !error.block && error.name == :raise_error &&
        args(error).one? && Prism::ConstantReadNode === args(error).first &&
        %i[ZeroDivisionError RangeError].include?(args(error).first.name)
      exception = args(error).first.name.to_s
      statements = YarvEnsure.block_statements(block.body)
      call = statements.last
      unless Prism::CallNode === call &&
             %i[matches? does_not_match? to not_to to_not new].include?(call.name)
        raise ArgumentError unless exception == "ZeroDivisionError"
        return {block:block,"direct_expression"=>true,"line"=>node.location.start_line,
                "expected_exception"=>"ZeroDivisionError","source_sha256"=>Digest::SHA256.hexdigest(node.slice)}
      end
      raise ArgumentError unless Prism::CallNode === call && !call.safe_navigation? && !call.block
      writes = statements[0...-1]
      writes.each do |stmt|
        raise ArgumentError unless (Prism::LocalVariableWriteNode === stmt ||
          Prism::LocalVariableOperatorWriteNode === stmt) && [0,1].include?(stmt.depth)
      end
      history = (history || []) + writes
      env = YarvMatcherInputs.environment(history)
      row = case call.name
            when :matches?, :does_not_match?
              raise ArgumentError unless args(call).one?
              # Ruby evaluates the receiver before the predicate argument.
              matcher_row(node,definitions,call.receiver,nil,call.name == :matches?,direct:true,env:env) do
                YarvMatcherInputs.evaluate(args(call).first,env)
              end
            when :to,:not_to,:to_not
              expectation(call,definitions,inside:true,history:history)
            when :new
              raise ArgumentError unless Prism::ConstantReadNode === call.receiver
              constructor_row(definitions,call.receiver.name.to_s,integers(call,constructor:true,env:env))
            else raise ArgumentError
            end
      info = definitions.fetch(row.fetch("predicate_key"))
      if info["array_matcher"]
        raise ArgumentError unless exception == "RangeError" && call.name != :does_not_match?
      else
        raise ArgumentError unless exception == "ZeroDivisionError" && YarvMatcherBridge.outcome_mode?(info)
      end
      row[:matcher_call] = call
      row[:exception_block] = block.node_id
      row[:inner_writes] = writes
      row[:inner_names] = block.locals
      row.except("expected_truth").merge("expected_exception"=>exception,
        "line"=>node.location.start_line,"source_sha256"=>Digest::SHA256.hexdigest(node.slice))
    end

    # Every path namespace contains the full route theorem. A failing initializer
    # has no successful path and never supplies an actual value to the method.
    def constructor_row(definitions,name,captures)
      key = definitions.key?(name) ? name : "#{name}#path0"
      info = definitions.fetch(key)
      raise ArgumentError unless info["method"] && info["captures"].size == captures.size
      {"constructor_only"=>true,"matcher"=>name,"definition"=>info["namespace"],
       "predicate_key"=>key,"arguments"=>captures}
    end

    def matcher_row(node,definitions,matcher,actual,positive,direct:false,inside:false,env:nil)
      constructor = Prism::CallNode === matcher && matcher.name == :new && Prism::ConstantReadNode === matcher.receiver
      captures = integers(matcher,constructor:constructor,env:env)
      name = constructor ? matcher.receiver.name.to_s : matcher.name.to_s
      begin
        base = definitions.fetch(path_key(definitions,name,captures))
        if constructor && (direct || inside) &&
           base.fetch("constructor_divisors",[]).any? { |d| integer_term(d,captures).zero? }
          return constructor_row(definitions,name,captures)
        end
      rescue ConstructorDivisionError
        raise unless constructor && (direct || inside)
        return constructor_row(definitions,name,captures)
      end
      actual = yield if block_given?
      raise ArgumentError unless Integer === actual
      raise ArgumentError unless constructor == %w[integer_rspec_class_method integer_rspec_class_outcomes].include?(base["scope"])
      raise ArgumentError unless base["block"] == "match"
      key = positive ? name : base.fetch("negative_definition",name)
      raise ArgumentError if direct && !positive && key == name && constructor
      expected = positive || key != name
      key = path_key(definitions,key,captures)
      info = definitions.fetch(key)
      raise ArgumentError unless info["captures"].length == captures.length
      {"line"=>node.location.start_line,"matcher"=>name,"definition"=>info["namespace"],
       "arguments"=>captures,"actual"=>actual,"positive"=>positive,
       "predicate_key"=>key,"expected_truth"=>expected,
       "source_sha256"=>Digest::SHA256.hexdigest(node.slice)}
    end

    def collect(node,definitions,rows,root:false)
      raise ArgumentError unless Prism::CallNode === node && !node.safe_navigation? &&
        Prism::BlockNode === node.block && !node.block.parameters &&
        Prism::StatementsNode === node.block.body && !node.block.body.body.empty?
      if root
        raise ArgumentError unless node.name == :describe && %w[RSpec ::RSpec].include?(node.receiver&.slice)
      else
        raise ArgumentError if node.receiver || !%i[describe context it specify example].include?(node.name)
      end
      labels = args(node)
      raise ArgumentError unless labels.size <= 1 && labels.all? { |n| Prism::StringNode === n || Prism::SymbolNode === n }
      body = node.block.body.body
      unless %i[it specify example].include?(node.name)
        body.each { |child| collect(child,definitions,rows) }
        return
      end
      write = ->(stmt) { Prism::LocalVariableWriteNode === stmt || Prism::LocalVariableOperatorWriteNode === stmt }
      bindings = body.any?(&write)
      raise ArgumentError if write.call(body.last)
      body.each_with_index do |child,i|
        next if write.call(child)
        row = expectation(child,definitions,history:(body.take(i) if bindings))
        row["start_offset"] = child.location.start_offset
        row["end_offset"] = child.location.end_offset
        if bindings
          if row.key?(:block) || row.key?(:exception_block)
            row[:outer_call] = child
          elsif !row.key?(:value_call) && !row.key?(:matcher_call)
            raise ArgumentError
          end
          row[:history] = body.take(i)
          row[:local_names] = node.block.locals
        end
        rows << row
      end
    end

    def observation(row,index,info,generalized)
      ns = row.fetch("definition")
      if row["constructor_only"]
        bound = row.fetch("input_namespace")
        goal = if info["trace"]
                 "#{ns}.initOutcome inputs#{index} = some (.error \"ZeroDivisionError\")"
               else
                 raise ArgumentError unless info["constructor_divisors"]
                 "#{ns}.sourceFields inputs#{index} = none /\\ " \
                 "#{ns}.runInit #{info['captures'].size} inputs#{index} #{ns}.initCode [] [] = none ∧ " \
                   "#{ns}.classSource inputs#{index} = none ∧ #{ns}.classRun inputs#{index} = .raised \"ZeroDivisionError\""
               end
        # A failed initializer has no actual parameter. The inferred law must
        # predict the fault for every possible value in that unused slot.
        arity = row.fetch("arguments").size
        premise = ""
        evidence = info["trace"] ? "rfl" : "⟨rfl,rfl,rfl,rfl⟩"
        if generalized && !info["trace"]
          premise = " (law : #{ns}.Law)"
          args = "(fun i => if i < #{arity} then inputs#{index} i else x)"
          goal = "(#{goal}) ∧ ∀ x : Int, #{ns}.prediction #{args} = none"
          evidence = "⟨#{evidence},fun x => (law #{args}).symm.trans rfl⟩"
        end
        return <<~LEAN
          def inputs#{index} (i : Nat) : Int := (#{bound}.inputs.take #{row["arguments"].length})[i]?.getD 0
          def check#{index} : Prop := #{bound}.holds ∧ (#{goal})
          theorem case#{index}#{premise} : check#{index} := And.intro #{bound}.checked #{evidence}
        LEAN
      end
      values = (row["arguments"] + [row["actual"]]).map { |v| "(#{v})" }.join(", ")
      inputs = row["input_namespace"] ? "#{row['input_namespace']}.inputs" : "([#{values}] : List Int)"
      env = if generalized
              "def env#{index} := #{ns}.inputEnv inputs#{index}"
            else
              "def env#{index} (i : Nat) : YarvVal := (#{inputs}[i]?.map YarvVal.int).getD .nilVal"
            end
      counts = "#{info["captures"].size} #{info["local_slots"]}"
      decoder = if info["array_matcher"]
                  "decodeArrayClosure #{counts} #{ns}.rawBlock"
                elsif info["method"]
                  "#{ns}.decodeMethod #{counts} #{ns}.initCode #{ns}.methodCode"
                else
                  "decodeClosure #{counts} #{ns}.rawBlock"
                end
      decode_goal = "#{decoder} = some #{ns}.emitted"
      if info["trace"]
        input = "(fun i => #{inputs}[i]?.getD 0)"
        decode_goal = "(#{ns}.selectedInit #{input} = some (#{info.fetch('trace').inspect},#{ns}.initCode) /\\ #{decode_goal})"
      end
      decode_goal = "(#{row['input_namespace']}.holds ∧ #{decode_goal})" if row["input_namespace"]
      eager = info.key?("constructor_divisors")
      source = eager ? "#{ns}.classSource inputs#{index}" : "#{ns}.sourceTree.denote env#{index}"
      vm = eager ? "#{ns}.classRun inputs#{index}" : "evalYarv #{ns}.emitted.length #{ns}.emitted env#{index}"
      if info["array_matcher"]
        raise ArgumentError if row["expected_exception"] && !info["array_index"]
        source = "#{ns}.arraySource env#{index}"
        vm = "#{ns}.arrayRun env#{index}"
      end
      outcome = if row["expected_exception"]
                  "(#{source}).map isTruthy = none /\\ (#{vm}) = .raised #{row.fetch("expected_exception").dump}"
                else
                  <<~LEAN
                    (#{source}).map isTruthy = some #{row["expected_truth"]} /\\
                    (match #{vm} with
                     | .returned v => some (isTruthy v)
                     | _ => none) = some #{row["expected_truth"]}
                  LEAN
                end
      proof = <<~LEAN
        #{env}
        def check#{index} : Prop :=
          #{decode_goal} /\\
          #{outcome.strip.gsub("\n","\n  ")}
      LEAN
      proof = "def inputs#{index} (i : Nat) : Int := #{inputs}[i]?.getD 0\n" + proof if generalized || eager
      return proof if generalized
      proof + "theorem case#{index} : check#{index} := And.intro #{YarvGeneralization.decode_term(info,row)} (And.intro rfl rfl)\n"
    end

    def prepare(source,constructor_outcomes:false)
      project = YarvSpecProject === source
      if project
        raise ArgumentError unless source.issues.empty?
        files = source.nodes
      else
        ast = Prism.parse(source)
        raise ArgumentError unless ast.success?
        files = {nil=>ast.value.statements.body}
      end
      definitions = {}
      groups = []
      proof = GenAudit.base("CrubyYarvSemantics") + "\nopen Rails.CrubyYarvSemantics\n"
      array_support = false
      outcome_support = false
      include_outcomes = lambda do
        next if outcome_support
        %w[yarv_outcomes.lean yarv_outcome_paths.lean].each do |file|
          proof << "\n" << File.read(File.join(__dir__,file),encoding:"UTF-8")
        end
        outcome_support = true
      end
      files.each do |file,nodes|
        nodes.each do |node|
          if Prism::ClassNode === node || (Prism::CallNode === node && node.name == :define)
            begin
              blocks = YarvMatcherBridge.prepare_blocks(node.slice)
            rescue ArgumentError
              blocks = YarvMatcherBridge.prepare_blocks(node.slice,outcomes:true,constructor_outcomes:constructor_outcomes)
              include_outcomes.call
            end
            if !array_support && blocks.values.any? { |entry| entry.first["array_matcher"] }
              proof << YarvArrayExpression.support << "\n"
              array_support = true
            end
            name = blocks.fetch(:match).first.fetch("matcher")
            raise ArgumentError if %w[expect describe context it specify example raise_error ZeroDivisionError RangeError].include?(name)
            raise ArgumentError if definitions.values.any? { |d| d["matcher"] == name }
            blocks.each do |mid,(info,body)|
              key = mid == :match ? name : "#{name}#match_when_negated"
              ns = "Matcher#{definitions.size}"
              variants = info.fetch("paths",[info])
              keys = variants.each_index.map { |i| info["paths"] ? "#{key}#path#{i}" : key }
              variants.each_with_index do |variant,i|
                id = keys.fetch(i)
                raise ArgumentError if definitions.key?(id)
                scope = info["paths"] ? "#{ns}.Path#{i}" : ns
                entry = variant.merge("namespace"=>scope,"definition_line"=>node.location.start_line)
                entry["file"] = file if project
                entry["path_keys"] = keys if info["paths"]
                entry["negative_definition"] = "#{name}#match_when_negated" if mid == :match && blocks.key?(:match_when_negated)
                definitions[id] = entry
              end
              proof << "\nnamespace #{ns}\n#{body}\nend #{ns}\n"
            end
          else
            groups << [file,node]
          end
        end
      end
      rows = []
      groups.each do |file,group|
        visible = definitions
        if project
          reachable = source.visible_from(file)
          visible = definitions.select { |_,info| reachable[info.fetch("file")] }
        end
        local = []
        collect(group,visible,local,root:true)
        local.each { |row| row["file"] = file } if project
        rows.concat(local)
      end
      raise ArgumentError if rows.empty?
      compiled = {}
      if rows.any? { |row| row.key?(:block) && row.key?(:outer_call) }
        include_outcomes.call
        proof << "\n" << File.read(File.join(__dir__,"yarv_fault_state.lean"),encoding:"UTF-8")
        proof << "\n" << File.read(File.join(__dir__,"yarv_ensure.lean"),encoding:"UTF-8")
      end
      if rows.any? { |row| row.key?(:value_call) || row.key?(:matcher_call) || row.key?(:history) }
        proof << "\n" << File.read(File.join(__dir__,"yarv_argument.lean"),encoding:"UTF-8")
      end
      rows.each_with_index do |row,index|
        next unless row["direct_expression"] || row.key?(:matcher_call)
        include_outcomes.call
        file = row["file"]
        compiled[file] ||= YarvExpectationBlocks.new(project ? source.source_for(file) : source)
        proof << "\n" << compiled[file].certificate(row,index)
      end
      [definitions,rows,proof]
    end

    def analyze(source:,dir:,candidates:nil,constructor_outcomes:false)
      definitions,rows,proof = prepare(source,constructor_outcomes:constructor_outcomes)
      proof << YarvGeneralization.laws(definitions,candidates) unless candidates.nil?
      rows.each_with_index do |row,i|
        next if row["direct_expression"]
        proof << observation(row,i,definitions.fetch(row["predicate_key"]),!candidates.nil?)
      end
      goals = rows.each_index.map { |i| "check#{i}" }.join(" /\\ ")
      if candidates.nil?
        term = YarvGeneralization.conjunction(rows.each_index.map { |i| "case#{i}" })
        proof << "\ntheorem allExpectations : #{goals} := #{term}\n"
      else
        proof << YarvGeneralization.generate(definitions,rows,goals)
      end
      cert = GenAudit.verify(dir,"spec_yarv.lean",proof)
      scope = candidates.nil? ? "closed_integer_matcher_expectations" : "integer_matcher_generalization"
      scope = "closed_integer_expression_expectations" if definitions.empty?
      result = {"status"=>cert.fetch("status"),"scope"=>scope,
       "candidates"=>candidates,
       "source_sha256"=>(YarvSpecProject === source ? source.digest : Digest::SHA256.hexdigest(source)),
       "definitions"=>definitions,
       "expectations"=>rows,"certificate"=>cert}
      result["project"] = source.manifest if YarvSpecProject === source
      result
    rescue ArgumentError, KeyError, IndexError, SyntaxError, CrubyYarvImporter::UnsupportedInstructionError
      {"status"=>"unknown","reason"=>"unsupported or ambiguous matcher specification"}
    end
  end
end
