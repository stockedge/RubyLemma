# frozen_string_literal: true
require_relative "yarv_index_sites"
require_relative "yarv_memory_hook"

module RailsFormal
  module YarvIndexHook
    @sources = {}
    @compiled = 0
    @pending = {}.compare_by_identity
    @lock = Mutex.new

    def self.generated(source,parent,offset,line,digest)
      return source unless String === source
      raw = source.dup.freeze
      @lock.synchronize do
        path = "eval:#{@sources.size}"
        edited = YarvIndexSites.rewrite(raw,path) || raw
        row = {"id"=>path,"source"=>raw,"parent"=>parent,"offset"=>offset,"line"=>line,
               "parent_sha256"=>digest,"compiled_sha256"=>Digest::SHA256.hexdigest(edited)}
        @sources[path] = row
        (@pending[Thread.current] ||= []) << row
        edited
      end
    end

    def self.compiled(tp)
      text = tp.eval_script
      return unless text
      caller_path = File.expand_path(tp.path).tr("\\","/").delete_prefix(YarvMemoryHook::ROOT)
      @lock.synchronize do
        stack = @pending[Thread.current]
        row = stack&.last
        if row && Digest::SHA256.hexdigest(text) == row["compiled_sha256"]
          stack.pop
          row["filename"] = tp.instruction_sequence.path
          row["first_line"] = tp.instruction_sequence.first_lineno
          row["caller"] = row["parent"].start_with?("eval:") ? tp.path : caller_path
          row["caller_line"] = tp.lineno
          row["ordinal"] = @compiled
          @compiled += 1
        elsif caller_path.start_with?("spec/","lib/","app/") || @sources.values.any? { |s| s["filename"] == tp.path }
          @unbound = true
        end
      end
    end

    def self.finish
      @trace.disable
      {"generated"=>@sources.values,"unbound_eval"=>!!@unbound || @pending.values.any?(&:any?)}
    end

    @trace = TracePoint.new(:script_compiled) { |tp| compiled(tp) }
    @trace.enable

    # The VM evaluates receiver and arguments once. For a compound assignment
    # it retains the same receiver and index across the RHS evaluation.
    class Receiver
      def initialize(target,site)
        @target,@site = target,site
      end

      def [](key)
        YarvMemoryHook.indexed(@target,key,@site,"[]") { @target[key] }
      end

      def []=(key,value)
        YarvMemoryHook.indexed(@target,key,@site,"[]=") { @target[key] = value }
      end
    end

    def self.wrap(target,path,offset,line,digest)
      return target unless Array === target || Hash === target
      return target unless target.instance_of?(Array) || target.instance_of?(Hash)
      Receiver.new(target,[path,offset,line,digest])
    end

    module Loader
      def load_iseq(path)
        file = File.expand_path(path).tr("\\","/")
        if file.start_with?(YarvMemoryHook::ROOT) && file.end_with?(".rb")
          relative = file.delete_prefix(YarvMemoryHook::ROOT)
          if relative.start_with?("spec/","lib/","app/")
            source = File.binread(file).force_encoding(Encoding::UTF_8)
            edited = YarvIndexSites.rewrite(source,relative)
            return compile(edited,file,file,1) if edited
          end
        end
        super if defined?(super)
      end
    end
  end
end

RubyVM::InstructionSequence.singleton_class.prepend(RailsFormal::YarvIndexHook::Loader)
