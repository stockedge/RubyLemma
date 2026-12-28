# frozen_string_literal: true

module RailsFormal
  # Independent serialization from the original ISeq, never from the
  # symbolic executor's stack, constants, label table or normalized calls.
  class GenGuardReplay
    MODEL = File.read(File.join(__dir__,"guard_replay.lean")).freeze
    SIMPLE = {putself: ".push .receiver",pop: ".pop",dup: ".copy 0",
      putobject_INT2FIX_0_: ".push (.num 0)",putobject_INT2FIX_1_: ".push (.num 1)",
      objtostring: ".stringify",anytostring: ".finishString",leave: ".leave",
      opt_not: ".neg",opt_plus: ".plus",opt_minus: ".minus",opt_mult: ".mul",opt_div: ".quot",opt_mod: ".rem",opt_neq: ".cmp (fun a b => Not (a = b))"}.freeze
    REL = {opt_eq: "=",opt_lt: "<",opt_le: "<=",opt_gt: ">",opt_ge: ">="}.freeze

    def initialize(seq,inputs,kind)
      @kind = kind
      @labels = {}
      @ops = []
      seq[13].each do |item|
        @labels[item] = @ops.length if Symbol === item && item.to_s.start_with?("label_")
        @ops << item if Array === item
      end
      reject if @ops.size > 512
      slots = Array.new(seq[10].size+3,".unset")
      seq[10].take(seq[11].fetch(:lead_num)).each_with_index do |name,i|
        type,id = inputs[name.to_s]
        slots[-1-i] = type == :bool ? ".flag (#{id} = true)" : ".num #{id}" if id
      end
      @init = "[#{slots.join(',')}]"
    end

    def replay_call
      "GuardVM.replay guardCode #{@ops.length} 0 hs #{@init} [] True"
    end

    def program
      code = @ops.map { |op| instruction(*op) }
      MODEL + "\nset_option maxRecDepth 4096\ndef guardCode : List GuardVM.Op := [\n  #{code.join(",\n  ")}]\n"
    end

    def theorem(i,params,path,result,hints)
      "theorem replayPath#{i} #{params} : GuardVM.replay guardCode #{@ops.length} 0 " \
        "[#{hints.join(',')}] #{@init} [] True = some (#{path},#{result}) := by rfl\n"
    end

    def completeness(rows,params,inputs,tree)
      args = inputs.values.map(&:last).join(" ")
      pattern = rows.each_index.map { |i| "h#{i}" }.reduce { |a,b| "(#{a} | #{b})" }
      proof = "theorem replayComplete #{params} : Exists fun hs : List Nat => Exists fun p : Prop => " \
        "And p (GuardVM.replay guardCode #{@ops.length} 0 hs #{@init} [] True = some (p,RubyText.run #{tree})) := by\n" \
        "  rcases bytecodeCoverage #{args} with #{pattern}\n"
      rows.each_with_index do |(_,_,hints),i|
        proof << "  . refine Exists.intro [#{hints.join(',')}] (Exists.intro _ (And.intro h#{i} ?_))\n" \
          "    rw [bytecodePath#{i} #{args} h#{i}]\n    exact replayPath#{i} #{args}\n"
      end
      proof
    end

    def soundness(rows,params,inputs,tree)
      args = inputs.values.map(&:last).join(" ")
      trie = {}
      rows.each_with_index do |(_,_,hints),i|
        leaf = hints.reduce(trie) { |node,hint| node[hint] ||= {} }
        reject if leaf.key?(:end)
        leaf[:end] = i
      end
      run = "GuardVM.replay guardCode #{@ops.length} 0"
      @unique = @ops.none? { |op| op.first == :opt_case_dispatch }
      @bool_cases = inputs.values.filter_map { |t,id| "cases #{id} <;> " if t == :bool }.join
      proof = +""
      if @unique
        select = rows.reverse_each.reduce("[]") { |rest,(path,_,hs)| "(if #{path} then [#{hs.join(',')}] else #{rest})" }
        proof << "def selectedPath #{params} : List Nat := #{select}\n"
      end
      binders = "#{params} (hs : List Nat) (p : Prop) (out : List UInt8) " \
        "(h : #{run} hs #{@init} [] True = some (p,out)) (hp : p)"
      route = @unique ? "hs = selectedPath #{args}" : "True"
      proof << "theorem replayResult #{binders} : And (out = RubyText.run #{tree}) (#{route}) := by\n"
      proof << hint_cases(trie,args,"  ")
      proof << "theorem replaySound #{binders} : out = RubyText.run #{tree} := (replayResult #{args} hs p out h hp).1\n"
      if @unique
        proof << "theorem pathUnique #{params} (a b : List Nat) (p q : Prop) (x y : List UInt8) " \
          "(ha : #{run} a #{@init} [] True = some (p,x)) (hb : #{run} b #{@init} [] True = some (q,y)) " \
          "(hp : p) (hq : q) : a = b := by\n" \
          "  exact (replayResult #{args} a p x ha hp).2.trans (replayResult #{args} b q y hb hq).2.symm\n"
      end
      proof << "theorem outputUnique #{params} (a b : List Nat) (p q : Prop) (x y : List UInt8) " \
        "(ha : #{run} a #{@init} [] True = some (p,x)) (hb : #{run} b #{@init} [] True = some (q,y)) " \
        "(hp : p) (hq : q) : x = y := by\n" \
        "  exact (replaySound #{args} a p x ha hp).trans (replaySound #{args} b q y hb hq).symm\n"
    end

    private

    # At an unlisted prefix Lean must reduce replay to none, including
    # for arbitrary extra suffixes and arbitrary out-of-range Nat hints.
    def hint_cases(node,args,indent)
      bad = "change none = some (p,out) at h; cases h"
      lines = ["#{indent}cases hs with"]
      if (i = node[:end])
        reject unless node.size == 1
        lines << "#{indent}| nil =>"
        lines << "#{indent}  rw [replayPath#{i} #{args}] at h"
        lines << "#{indent}  cases h"
        lines << "#{indent}  refine And.intro (bytecodePath#{i} #{args} hp).symm ?_"
        if @unique
          lines << "#{indent}  unfold selectedPath"
          lines << "#{indent}  repeat' first | rfl | split | (exfalso; #{@bool_cases}simp_all <;> omega)"
        else
          lines << "#{indent}  trivial"
        end
        lines << "#{indent}| cons n hs => #{bad}"
      else
        lines << "#{indent}| nil => #{bad}"
        lines << "#{indent}| cons n hs =>"
        indent += "  "
        (0..node.keys.max).each do |n|
          lines << "#{indent}cases n with"
          if node[n]
            lines << "#{indent}| zero =>"
            lines << hint_cases(node[n],args,indent+"  ").chomp
          else
            lines << "#{indent}| zero => #{bad}"
          end
          lines << "#{indent}| succ n =>"
          indent += "  "
        end
        lines << "#{indent}#{bad}"
      end
      lines.join("\n")+"\n"
    end

    def reject
      throw :unsupported,nil
    end

    def bound(n)
      return "none" if n.nil?
      reject unless Integer === n && n.bit_length <= 1024
      "(some (#{n}))"
    end

    def instruction(op,arg=nil,extra=nil)
      return SIMPLE[op] if SIMPLE.key?(op)
      return ".cmp (fun a b => a #{REL[op]} b)" if REL.key?(op)
      case op
      when :putobject,:putstring,:putchilledstring
        case arg
        when Integer then ".push (.num (#{arg}))"
        when String then ".push (.bytes [#{arg.unpack('C*').join(',')}])"
        when Range then ".push (.interval #{bound(arg.begin)} #{bound(arg.end)} #{arg.exclude_end?})"
        else reject
        end
      when :getlocal_WC_0 then ".load #{arg}"
      when :setlocal_WC_0 then ".store #{arg}"
      when :topn then ".copy #{arg}"
      when :concatstrings then ".concat #{arg}"
      when :jump then ".jump #{@labels.fetch(arg)}"
      when :branchif,:branchunless then ".branch #{op == :branchif} #{@labels.fetch(arg)}"
      when :opt_case_dispatch
        pairs = arg.each_slice(2).map do |key,label|
          reject unless Integer === key
          "(#{key},#{@labels.fetch(label)})"
        end
        ".dispatch [#{pairs.join(',')}] #{@labels.fetch(extra)}"
      when :opt_succ
        reject unless arg.eql?({mid: :succ,flag:16,orig_argc:0}) && extra.nil?
        ".successor"
      when :send,:opt_send_without_block
        reject if extra
        case arg.fetch(:mid)
        when @kind then ".invoke"
        when :next,:pred
          reject unless op == :opt_send_without_block && arg.eql?({mid:arg[:mid],flag:16,orig_argc:0}) && extra.nil?
          arg[:mid] == :pred ? ".predecessor" : ".successor"
        when :+@,:-@
          reject unless op == :opt_send_without_block && arg.eql?({mid:arg[:mid],flag:16,orig_argc:0}) && extra.nil?
          arg[:mid] == :-@ ? ".negate" : ".positive"
        when :~
          reject unless op == :opt_send_without_block && arg.eql?({mid: :~,flag:16,orig_argc:0}) && extra.nil?
          ".complement"
        when :abs,:magnitude
          reject unless arg.eql?({mid:arg[:mid],flag:16,orig_argc:0}) && extra.nil?
          ".magnitude"
        when :===,:cover?,:include?,:member? then ".member"
        when :+ then ".plus"
        when :- then ".minus"
        when :* then ".mul"
        when :/ then ".quot"
        when :% then ".rem"
        when :! then ".neg"
        when :== then ".cmp (fun a b => a = b)"
        when :<,:<=,:>,:>= then ".cmp (fun a b => a #{arg[:mid]} b)"
        else reject
        end
      else reject
      end
    end
  end
end
