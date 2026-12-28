# frozen_string_literal: true
require "prism"
require_relative "gen_guard_projection"

module RailsFormal
  # A bounded source discovery pass, never used to discharge an eval obligation.
  # Values are discarded at scope boundaries and across possible mutations.
  module GenStringCandidates
    MAX_BYTES = 65_536
    MAX_VALUES = 16
    MAX_LOCALS = 64

    def visit_statements_node(node)
      flow_statements(node, [{}])
    end

    def trim_links
      @trim_links ||= {}
    end

    def trim_rows
      @trim_rows ||= {}
    end

    def substitution_rows
      @substitution_rows ||= {}
    end

    private

    # Visit each syntactic site once. Keep bindings from the same arm together
    # until the next assignment or call, including fallthrough without else.
    def flow_statements(node, paths)
      outer = @paths
      return paths unless node
      node.body.each do |statement|
        @paths = paths
        paths = flow_statement(statement, paths)
      end
      paths
    ensure
      @paths = outer
    end

    GUARDS = Object.new.freeze
    # Split on the left operand first. Only paths which reach the right
    # operand acquire constraints from it. nil means unsupported or over budget.
    def comparison_split(paths,test)
      return if test.block || test.safe_navigation?
      args = test.arguments&.arguments
      return unless args&.one?
      op = test.name
      membership = %i[cover? include? member?].include?(op)
      if membership
        range = test.receiver
        if Prism::ParenthesesNode === range && Prism::StatementsNode === range.body && range.body.body.one?
          range = range.body.body.first
        end
        return unless Prism::RangeNode === range
        return unless [range.left,range.right].compact.all?(Prism::IntegerNode)
        form = affine_guard(args.first)
        lower = range.left&.value
        upper = range.right.value + (range.exclude_end? ? 0 : 1) if range.right
      else
        return unless %i[< <= > >= == !=].include?(op)
        form = combine_guard(affine_guard(test.receiver),affine_guard(args.first),:-)
        case op
        when :< then upper = 0
        when :<= then upper = 1
        when :> then lower = 1
        when :>= then lower = 0
        when :==,:!= then lower,upper = 0,1
        end
      end
      unless form
        tree = if membership
                 projection_node(args.first)
               else
                 ["-",projection_node(test.receiver),projection_node(args.first)]
               end
        return unless Array === tree && GenGuardProjection.valid?(tree)
        key = "expr:" + JSON.generate(tree)
        return if key.bytesize > 16_384
        return integer_split(paths,key,lower,upper,op == :!=)
      end
      return unless form && form.first
      name = form.first
      loop do
        _,scale,offset,inner,divisor = form
        if scale.zero?
          inside = (!lower || lower <= offset) && (!upper || offset < upper)
          # Retain a total integer partition so the runtime can check the input type.
          return integer_split(paths,name,0,0,inside != (op == :!=))
        end
        # Pull [lower,upper) back through scale*x+offset with exact integer rounding.
        if scale.negative?
          lower,upper = upper && (upper-offset).div(scale)+1,lower && (lower-offset).div(scale)+1
        else
          lower = -(offset-lower).div(scale) if lower
          upper = -(offset-upper).div(scale) if upper
        end
        break unless inner
        # For d < 0 the strict upper endpoint becomes a strict lower bound.
        if divisor.positive?
          lower *= divisor if lower
          upper *= divisor if upper
        else
          lower,upper = upper && upper*divisor+1,lower && lower*divisor+1
        end
        form = inner
      end
      integer_split(paths,name,lower,upper,op == :!=)
    end

    def projection_node(node,depth=0)
      return if depth >= 64
      case node
      when Prism::IntegerNode then node.value
      when Prism::LocalVariableReadNode then node.name.to_s if node.depth.zero?
      when Prism::ParenthesesNode
        return unless Prism::StatementsNode === node.body && node.body.body.one?
        projection_node(node.body.body.first,depth+1)
      when Prism::CallNode
        if %i[succ next pred].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return [node.name.to_s,projection_node(node.receiver,depth+1)]
        end
        if node.name == :~ && !node.safe_navigation? && !node.arguments && !node.block
          return ["~",projection_node(node.receiver,depth+1)]
        end
        if %i[abs magnitude].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return ["abs",projection_node(node.receiver,depth+1)]
        end
        if %i[+@ -@].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          return [node.name.to_s,projection_node(node.receiver,depth+1)]
        end
        return if node.safe_navigation? || node.block || !%i[+ - * / %].include?(node.name)
        return unless node.arguments&.arguments&.one?
        [node.name.to_s,projection_node(node.receiver,depth+1),
         projection_node(node.arguments.arguments.first,depth+1)]
      end
    end

    def affine_guard(node,depth=0)
      return if depth >= 64
      case node
      when Prism::IntegerNode
        [nil,0,node.value] if node.value.bit_length <= 1024
      when Prism::LocalVariableReadNode
        [node.name.to_s,1,0] if node.depth.zero?
      when Prism::ParenthesesNode
        return unless Prism::StatementsNode === node.body && node.body.body.one?
        affine_guard(node.body.body.first,depth+1)
      when Prism::CallNode
        if %i[+@ -@].include?(node.name) && !node.safe_navigation? && !node.arguments && !node.block
          term = affine_guard(node.receiver,depth+1)
          return node.name == :-@ ? combine_guard([nil,0,0],term,:-) : term
        end
        return if node.safe_navigation? || node.block || !%i[+ - * / %].include?(node.name)
        return unless node.arguments&.arguments&.one?
        if [:/,:%].include?(node.name)
          rhs = node.arguments.arguments.first
          return unless Prism::IntegerNode === rhs && !rhs.value.zero? && rhs.value.bit_length <= 1024
          inner = affine_guard(node.receiver,depth+1)
          return unless inner
          if node.name == :%
            return [nil,0,inner[2] % rhs.value] unless inner.first
            steps = ["% #{rhs.value}"]
            while inner
              name,a,b,inner,d = inner
              steps.unshift("+ #{b}") unless b.zero?
              steps.unshift("* #{a}") unless a == 1
              steps.unshift("/ #{d}") if inner
            end
            return [[name,*steps].join(" | "),1,0]
          end
          return [nil,0,inner[2].div(rhs.value)] unless inner.first
          return [inner.first,1,0,inner,rhs.value]
        end
        combine_guard(affine_guard(node.receiver,depth+1),affine_guard(node.arguments.arguments.first,depth+1),node.name)
      end
    end

    def combine_guard(left,right,op)
      return unless left && right
      x,a,b = left
      y,c,d = right
      return if x && y && (x != y || left.drop(3) != right.drop(3))
      case op
      when :+ then scale,offset = a+c,b+d
      when :- then scale,offset = a-c,b-d
      when :*
        return if x && y
        scale,offset = a*d+b*c,b*d
      else return
      end
      [x || y,scale,offset,*(x ? left : right).drop(3)] if scale.bit_length <= 1024 && offset.bit_length <= 1024
    end

    def integer_split(paths,name,lower,upper,invert)
      yes,no = paths,[]
      [[lower,false],[upper,true]].each do |bound,inside|
        next unless bound
        return if bound.bit_length > 1024
        key = "#{name} < #{bound}"
        pass,fail = [inside,!inside].map do |truth|
          yes.filter_map do |env|
            guards = env.fetch(GUARDS,{})
            next if guards.any? do |other,value|
              var,cut = other.split(" < ",2)
              cut && var == name && truth != value && (truth ? cut.to_i >= bound : cut.to_i <= bound)
            end
            env.merge(GUARDS=>guards.merge(key=>truth))
          end
        end
        yes = pass
        no.concat(fail)
        return if yes.size + no.size > MAX_VALUES
      end
      invert ? [no,yes] : [yes,no]
    end

    def guard_split(paths,test,budget = [64])

      return if (budget[0] -= 1).negative?
      case test
      when Prism::LocalVariableReadNode
        return unless test.depth.zero?
        key = test.name.to_s
        pair = [true,false].map do |truth|
          paths.filter_map do |env|
            guards = env.fetch(GUARDS,{})
            next if guards.key?(key) && guards[key] != truth
            env.merge(GUARDS=>guards.merge(key=>truth))
          end
        end
      when Prism::ParenthesesNode
        return unless Prism::StatementsNode === test.body && test.body.body.one?
        return guard_split(paths,test.body.body.first,budget)
      when Prism::CallNode
        return comparison_split(paths,test) unless test.name == :!
        return unless test.name == :! && !test.arguments && !test.block && !test.safe_navigation?
        return guard_split(paths,test.receiver,budget)&.reverse
      when Prism::AndNode, Prism::OrNode
        left = guard_split(paths,test.left,budget)
        return unless left
        conjunction = Prism::AndNode === test
        right = guard_split(left[conjunction ? 0 : 1],test.right,budget)
        return unless right
        pair = conjunction ? [right[0],left[1]+right[1]] : [left[0]+right[0],right[1]]
      else
        return
      end
      pair if pair.sum(&:size) <= MAX_VALUES
    end

    # Each when consumes only the environments missed by all earlier tests.
    def when_paths(node,remaining)
      subject = node.predicate
      return if subject && !(Prism::LocalVariableReadNode === subject && subject.depth.zero?)
      return if node.conditions.size >= MAX_VALUES
      budget = [64]
      count = 0
      arms = node.conditions.map do |arm|
        hits = []
        arm.conditions.each do |test|
          if subject
            return if (budget[0] -= 1).negative?
            case test
            when Prism::IntegerNode
              lo,hi = test.value,test.value+1
            when Prism::RangeNode
              return unless [test.left,test.right].compact.all?(Prism::IntegerNode)
              lo = test.left&.value
              hi = test.right && test.right.value + (test.exclude_end? ? 0 : 1)
            else
              return
            end
            split = integer_split(remaining,subject.name.to_s,lo,hi,false)
          else
            split = guard_split(remaining,test,budget)
          end
          return unless split
          matched,remaining = split
          count += matched.size
          return if count + remaining.size > MAX_VALUES
          hits.concat(matched)
        end
        hits
      end
      arms << remaining
    end

    def flow_statement(node, paths)


      @paths = paths
      case node
      when Prism::IfNode, Prism::UnlessNode
        visit(node.predicate)
        branches = guard_split(paths,node.predicate)
        unless branches
          paths = [{}] unless simple_guard?(node.predicate)
          branches = [paths,paths]
        end
        branches.reverse! if Prism::UnlessNode === node
        yes = flow_statements(node.statements,branches.first)
        paths = branches.last
        alt = Prism::IfNode === node ? node.subsequent : node.else_clause
        no = if Prism::IfNode === alt
               flow_statement(alt,paths)
             else
               flow_statements(alt&.statements,paths)
             end
        capped_paths(yes + no)
      when Prism::CaseNode
        if (groups = when_paths(node,paths))
          visit(node.predicate) if node.predicate
          results = node.conditions.zip(groups).flat_map do |arm,group|
            arm.conditions.each { |test| visit(test) }
            flow_statements(arm.statements,group)
          end
          return capped_paths(results + flow_statements(node.else_clause&.statements,groups.last))
        end
        visit(node.predicate) if node.predicate

        paths = [{}] unless simple_guard?(node.predicate)
        results = []
        overflow = false
        node.conditions.each do |arm|
          @paths = paths
          arm.conditions.each { |item| visit(item) }
          paths = [{}] unless arm.conditions.all? { |item| simple_guard?(item) }
          branch = flow_statements(arm.statements,paths)
          next if overflow
          results = (results + branch).uniq
          overflow = results.size > MAX_VALUES
        end
        fallback = flow_statements(node.else_clause&.statements,paths)
        overflow ? [{}] : capped_paths(results + fallback)
      else
        visit(node)
        return [{}] unless Prism::LocalVariableWriteNode === node && node.depth.zero?
        assign_paths(paths,node.name,node.value)
      end
    end

    def assign_paths(paths,name,value)
      rows = guarded_values(value,paths)
      return [{}] unless rows
      rows.map do |env,values|
        next {} unless values
        next {} if !env.key?(name) && env.keys.count { |k| Symbol === k } >= MAX_LOCALS
        guards = env.fetch(GUARDS,{}).reject { |key,_| GenGuardProjection.references?(GenGuardProjection.tree(key.split(" < ",2).first),name.to_s) }
        env.merge(name=>values,GUARDS=>guards)
      end.uniq
    end

    def simple_guard?(node)

      !node || Prism::LocalVariableReadNode === node || Prism::IntegerNode === node ||
        Prism::SymbolNode === node || Prism::StringNode === node ||
        Prism::TrueNode === node || Prism::FalseNode === node || Prism::NilNode === node
    end

    def capped_paths(paths)
      unique = paths.uniq
      unique.size <= MAX_VALUES ? unique : [{}]
    end

    # Restart only the pure string builder on a newly encountered predicate.
    # This also handles correlated ternaries inside interpolation and format.
    def guarded_values(node,paths)
      queue = paths.dup
      rows = []
      until queue.empty?
        env = queue.shift
        split = catch(:gen_guard_split) do
          rows << [env,values_in(node,env)]
          nil
        end
        next unless split
        queue.concat(split)
        return if rows.size + queue.size > MAX_VALUES
      end
      rows
    end

    def values_in(node,env)
      outer = @candidates
      @candidates = env
      candidate_values(node)
    ensure
      @candidates = outer
    end

    def eval_candidates(arg)
      @substitution_target = arg
      @substitution_trace = []
      @trim_trace = []
      @trim_edges = []
      @trim_producers = {}.compare_by_identity
      all = []
      guards = {}
      rows = guarded_values(arg,@paths || [{}])
      return unless rows
      rows.each do |env,values|
        return unless values
        values.each { |v| (guards[v] ||= []) << env.fetch(GUARDS,{}) }
        all |= values
        return if all.size > MAX_VALUES
      end
      return if all.empty?
      [all,all.map { |v| guards.fetch(v).uniq }]
    end

    def single_value(body)
      candidate_values(body.body.first) if Prism::StatementsNode === body && body.body.one?
    end

    def joins(left, right)
      return unless left && right && left.size * right.size <= MAX_VALUES
      left.product(right).map do |a,b|
        return unless String === a && String === b && a.bytesize + b.bytesize <= MAX_BYTES
        a + b
      end.uniq
    rescue Encoding::CompatibilityError
      nil
    end

    # Each array is a single alternative. Never flatten it into independent
    # source strings, including when passed through a local variable.
    def candidate_tuples(nodes)
      return if nodes.size > MAX_LOCALS
      rows = [[]]
      nodes.each do |node|
        values = candidate_values(node)
        return unless values && rows.size * values.size <= MAX_VALUES &&
          values.all? { |v| String === v || Integer === v }
        rows = rows.product(values).map { |row,v| row + [v] }
      end
      rows
    end

    def bounded_format(template,args)
      return unless template.valid_encoding? && template.encoding.ascii_compatible?
      out = String.new(encoding: template.encoding)
      pos = 0
      index = 0
      while (mark = template.byteindex("%",pos))
        out << template.byteslice(pos,mark-pos)
        kind = template.getbyte(mark+1)
        if kind == 37
          out << "%"
        else
          value = args[index]
          return unless (kind == 115 && (String === value || Integer === value)) ||
            (kind == 100 && Integer === value)
          out << value.to_s
          index += 1
        end
        return if out.bytesize > MAX_BYTES
        pos = mark+2
      end
      out << template.byteslice(pos..)
      out if index == args.size && out.bytesize <= MAX_BYTES
    end

    def builder_values(node)
      return if node.block || node.safe_navigation?
      args = node.arguments&.arguments || []
      case node.name
      when :+
        return joins(candidate_values(node.receiver),candidate_values(args.first)) if args.one?
        return
      when :strip, :lstrip, :rstrip, :chop, :chomp, :delete_prefix, :delete_suffix
        if [:delete_prefix, :delete_suffix].include?(node.name)
          return unless args.one?
        elsif node.name == :chomp
          return unless args.empty? || args.one?
        else
          return unless args.empty?
        end

        texts = candidate_values(node.receiver)
        arguments = args.empty? ? nil : candidate_values(args.first)
        return unless texts && (args.empty? || arguments)
        return if texts.size * (arguments ? arguments.size : 1) > MAX_VALUES
        return unless (texts + Array(arguments)).all? do |v|
          String === v && v.bytesize <= MAX_BYTES && v.valid_encoding? &&
            [Encoding::UTF_8, Encoding::US_ASCII].include?(v.encoding)
        end

        values = texts.product(arguments || [node.name == :chomp ? "\n" : ""]).map do |text, argument|
          output = case node.name
          when :chomp then text.chomp(argument)
          when :delete_prefix then text.delete_prefix(argument)
          when :delete_suffix then text.delete_suffix(argument)
          when :strip then text.strip
          when :lstrip then text.lstrip
          when :rstrip then text.rstrip
          when :chop then text.chop
          end
          if @trim_trace && @trim_trace.size < 129
            row = [node.name, text, argument, output, node.equal?(@substitution_target)]
            parent = @trim_producers[text]
            @trim_producers[output] = @trim_trace.size
            @trim_edges << [parent, row.map { |v| String === v ? v.dup.freeze : v }.freeze].freeze
            @trim_trace << row
          end
          output
        end
        return values.uniq
      when :sub, :gsub
        return unless args.size == 2
        texts = candidate_values(node.receiver)
        patterns = candidate_values(args[0])
        replacements = candidate_values(args[1])
        return unless texts && patterns && replacements &&
          texts.all? { |v| String === v && v.valid_encoding? && (v.encoding == Encoding::UTF_8 || v.encoding == Encoding::US_ASCII) } &&
          patterns.all? { |v| String === v && v.valid_encoding? && (v.encoding == Encoding::UTF_8 || v.encoding == Encoding::US_ASCII) && !v.empty? } &&
          replacements.all? { |v| String === v && v.valid_encoding? && (v.encoding == Encoding::UTF_8 || v.encoding == Encoding::US_ASCII) && !v.include?("\\") } &&
          texts.size * patterns.size * replacements.size <= MAX_VALUES
        return texts.product(patterns, replacements).map do |text, pattern, replacement|
          count = if node.name == :sub
            text.byteindex(pattern) ? 1 : 0
          else
            text.scan(pattern).size
          end
          return if text.bytesize + count * (replacement.bytesize - pattern.bytesize) > MAX_BYTES
          output = text.public_send(node.name, pattern, replacement)
          @substitution_trace << [node.name, text, pattern, replacement, output] if node.equal?(@substitution_target) && @substitution_trace.size < 17
          output
        end.uniq
      when :join
        return if args.size > 1
        templates = args.empty? ? [""] : candidate_values(args.first)
        rows = candidate_values(node.receiver)
        return unless rows&.all?(Array)
      when :%
        return unless args.one?
        templates = candidate_values(node.receiver)
        rows = candidate_values(args.first)&.map { |v| Array === v ? v : [v] }
      when :format,:sprintf
        return if node.receiver || args.empty?
        templates = candidate_values(args.first)
        rows = candidate_tuples(args.drop(1))
      else
        return
      end
      return unless templates&.all?(String) && rows && templates.size * rows.size <= MAX_VALUES
      templates.product(rows).map do |template,row|
        if node.name == :join
          parts = row.map(&:to_s)
          return if parts.sum(&:bytesize) + [parts.size-1,0].max * template.bytesize > MAX_BYTES
          parts.join(template)
        else
          bounded_format(template,row) || (return)
        end
      end.uniq
    rescue Encoding::CompatibilityError, ArgumentError
      nil
    end

    def candidate_values(node)

      case node
      when Prism::ArrayNode
        candidate_tuples(node.elements)
      when Prism::StringNode
        [node.unescaped] if node.unescaped.bytesize <= MAX_BYTES
      when Prism::IntegerNode
        [node.value]
      when Prism::LocalVariableReadNode
        @candidates[node.name] if node.depth.zero? && @candidates
      when Prism::ParenthesesNode
        single_value(node.body)
      when Prism::InterpolatedStringNode
        node.parts.reduce([""]) do |acc,part|
          values = if Prism::EmbeddedStatementsNode === part
                     single_value(part.statements)&.map { |v| return if Array === v; v.to_s }
                   elsif Prism::StringNode === part
                     candidate_values(part)
                   end
          joins(acc, values)
        end
      when Prism::IfNode, Prism::UnlessNode
        alt = Prism::IfNode === node ? node.subsequent : node.else_clause
        return unless alt
        if (branches = guard_split([@candidates],node.predicate))
          branches.reverse! if Prism::UnlessNode === node
          alternatives = branches.flatten(1)
          throw :gen_guard_split,alternatives if alternatives.size > 1
          return single_value(node.statements) unless branches.first.empty?
          return Prism::IfNode === alt ? candidate_values(alt) : single_value(alt.statements)
        end
        return unless simple_guard?(node.predicate) || @candidates.empty?
        left = single_value(node.statements)
        right = Prism::IfNode === alt ? candidate_values(alt) : single_value(alt.statements)
        (left + right).uniq if left && right && left.size + right.size <= MAX_VALUES
      when Prism::CaseNode
        return unless node.else_clause && node.conditions.size < MAX_VALUES && simple_guard?(node.predicate)
        if (groups = when_paths(node,[@candidates]))
          alternatives = groups.flatten(1)
          throw :gen_guard_split,alternatives if alternatives.size > 1
          arm = (node.conditions + [node.else_clause])[groups.index { |g| !g.empty? }]
          return single_value(arm.statements)
        end
        all = []
        (node.conditions + [node.else_clause]).each do |arm|
          return if Prism::WhenNode === arm && !arm.conditions.all? { |v| simple_guard?(v) }
          items = single_value(arm.statements)
          return unless items
          all |= items
          return if all.size > MAX_VALUES
        end
        all
      when Prism::CallNode
        builder_values(node)
      end
    end
  end
end
