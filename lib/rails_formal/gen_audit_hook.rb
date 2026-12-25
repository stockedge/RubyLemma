# frozen_string_literal: true
require "digest"
require_relative "gen_worker_process"
require_relative "gen_db_delta"
require "json"
require_relative "gen_source_audit"
require_relative "gen_guard_runtime"
require_relative "gen_eval_scope"
require "rspec/core"
require "rspec/expectations"

module RailsFormal
  # Passive evidence only. No matcher, application method or eval string is replayed.
  module GenAuditHook
    extend self
    extend GenWorkerProcess
    @events = []
    @lock = Mutex.new
    @truncated = false
    @errors = 0

    def record(kind, fields)
      @lock.synchronize do
        if @events.size >= 10_000
          @truncated = true
        else
          fields["worker_seq"] = worker_sequence if @sequence_path
          @events << fields.merge("kind"=>kind, "example"=>(@worker_example || RSpec.current_example&.id),
                                  "thread"=>Thread.current.object_id)
        end
      end
    rescue StandardError
      @errors += 1
    end

    # Reflection must not call an application's singleton length/bytesize.
    def builtin_text?(value, key: false)
      return false unless String === value && Object.instance_method(:class).bind_call(value).equal?(String)
      reader = Object.instance_method(:method)
      %i[encoding valid_encoding? length size bytesize empty?].all? do |name|
        method = reader.bind_call(value,name)
        method.owner.equal?(String) && method.source_location.nil? && method.original_name == name
      end && (value.encoding == Encoding::UTF_8 || (key && value.encoding == Encoding::US_ASCII)) && value.valid_encoding?
    end

    def native_array_length(value)
      return unless Array === value && Object.instance_method(:class).bind_call(value).equal?(Array)
      reader = Object.instance_method(:method)
      %i[length size empty?].each do |name|
        method = reader.bind_call(value,name)
        return unless method.owner.equal?(Array) && !method.source_location && method.original_name == name
      end
      Array.instance_method(:length).bind_call(value)
    rescue NameError
      nil
    end

    def hash_slot(value,body)
      ops = body.to_a[13].grep(Array)
      fetch = ops[2] == [:opt_send_without_block,{mid: :fetch,flag: 16,orig_argc: 1}] ||
        ops[3] == [:opt_send_without_block,{mid: :fetch,flag: 16,orig_argc: 2}]
      klass = Object.instance_method(:class).bind_call(value)
      indifferent = !klass.equal?(Hash)
      if indifferent
        return unless defined?(ActiveSupport) && !ActiveSupport.autoload?(:HashWithIndifferentAccess) &&
          ActiveSupport.const_defined?(:HashWithIndifferentAccess,false) &&
          klass.equal?(ActiveSupport::HashWithIndifferentAccess)
        gem = defined?(Gem) && Gem.loaded_specs["activesupport"]
        return unless gem
        file = File.realpath(File.join(gem.full_gem_path,"lib/active_support/hash_with_indifferent_access.rb"))
        %i[[] key? fetch default convert_key].each do |name|
          m = Object.instance_method(:method).bind_call(value,name)
          return unless m.owner.equal?(klass) && m.original_name == name && m.source_location &&
            File.realpath(m.source_location.first) == file
        end
      end
      %i[[] key? fetch default default_proc compare_by_identity?].each do |name|
        m = Hash.instance_method(name)
        return unless m.owner.equal?(Hash) && !m.source_location && m.original_name == name
        next if indifferent && %i[[] key? fetch default].include?(name)
        return unless Object.instance_method(:method).bind_call(value,name).owner.equal?(Hash)
      end
      return if Hash.instance_method(:compare_by_identity?).bind_call(value)
      unless fetch
        return unless nil.equal?(Hash.instance_method(:default_proc).bind_call(value)) &&
          nil.equal?(Hash.instance_method(:default).bind_call(value))
      end
      return if Hash.instance_method(:size).bind_call(value) > 128
      return unless ops.first == [:getlocal_WC_0,3]
      literal = ops[1]
      return unless literal && (fetch || literal.first == :opt_aref_with || ops[2]&.first == :opt_aref ||
        ops[2] == [:opt_send_without_block,{mid: :key?,flag: 16,orig_argc: 1}])
      return unless literal && (id = GenHash.key(literal[1]))
      slot = {"key_digest"=>Digest::SHA256.hexdigest(id.pack("C*")),"present"=>false}
      slot["mode"] = indifferent ? "indifferent" : "exact"
      id[0] = 0 if indifferent
      slot["storage_digest"] = Digest::SHA256.hexdigest(id.pack("C*"))
      Hash.instance_method(:each_pair).bind_call(value) do |k,v|
        return if indifferent && Symbol === k
        return unless Symbol === k || (builtin_text?(k,key: true) && String.instance_method(:bytesize).bind_call(k) <= 128)
        if String === k
          return unless %i[bytes ascii_only?].all? do |name|
            m = Object.instance_method(:method).bind_call(k,name)
            m.owner.equal?(String) && !m.source_location && m.original_name == name
          end
        end
        next unless GenHash.key(k) == id
        return unless nil.equal?(v) || (Integer === v && v.bit_length <= 256)
        slot.merge!("present"=>true,"value"=>v)
      end
      slot
    rescue NameError
      nil
    end

    def array_snapshot(value)


      return unless Array === value && Object.instance_method(:class).bind_call(value).equal?(Array)
      reader = Object.instance_method(:method).bind_call(value,:[])
      return unless reader.owner.equal?(Array) && !reader.source_location && reader.original_name == :[]
      values = reader.call(0,65)
      return unless values.size <= 64 && values.all? { |v| nil.equal?(v) || (Integer === v && v.bit_length <= 256) }
      values
    end

    # TracePoint exposes the current lookup, not a proof of dispatch. Keep
    # the call separate from matcher_body and never replay user code.
    def helper_call(tp, frames)
      callee, caller_frame = frames
      return unless callee && caller_frame && callee.absolute_path && caller_frame.absolute_path
      owner = Object.instance_method(:singleton_class).bind_call(tp.self)
      return unless tp.defined_class.equal?(owner) && tp.callee_id == tp.method_id
      method = owner.instance_method(tp.method_id)
      return unless method.owner.equal?(owner) && method.source_location == [tp.path,tp.lineno]
      body = RubyVM::InstructionSequence.of(method)
      return unless body && body.absolute_path && body.to_a[9] == :method
      path = File.realpath(body.absolute_path)
      root = File.realpath(Dir.pwd) + "/"
      return unless path.start_with?(root) && File.realpath(callee.absolute_path) == path
      caller_path = File.realpath(caller_frame.absolute_path)
      return unless caller_path.start_with?(root)
      name = Object.instance_method(:instance_variable_get).bind_call(tp.self,:@name)
      return unless Symbol === name
      fields = GenMatcherTranslation.identity(body.to_a).merge(
        "matcher_name"=>name.to_s, "method"=>tp.method_id.to_s, "semantics"=>"unknown",
        "path"=>path.delete_prefix(root), "sha256"=>Digest::SHA256.file(path).hexdigest,
        "caller_path"=>caller_path.delete_prefix(root), "caller_line"=>caller_frame.lineno)
      params = tp.parameters
      if params.size <= 32 && params.all? { |kind,key| kind == :req && key } &&
         params.map(&:last).uniq.size == params.size
        args = params.map { |_,key| tp.binding.local_variable_get(key) }
        fields["arguments"] = args if args.all? { |v| Integer === v && v.bit_length <= 256 }
      end
      fields["mutation_watch"] = true
      fields["return"] = {}
      record("matcher_helper_call",fields)
      [method,body,fields["return"]]
    rescue StandardError
      @errors += 1
      nil
    end

    # Singleton callbacks run on the mutating thread, which need not be
    # the thread blocked in the helper. Inspect all active frames for the
    # affected owner. Unrelated changes on that owner do not taint a call.
    def helper_mutation(receiver,stacks)
      owner = Object.instance_method(:singleton_class).bind_call(receiver)
      stacks.values.flatten(1).compact.each do |before,body,result|
        next unless before.owner.equal?(owner)
        begin
          current = Module.instance_method(:instance_method).bind_call(owner,before.name)
          next if current == before && RubyVM::InstructionSequence.of(current).equal?(body)
          result["intermediate"] = "changed"
        rescue NameError
          result["intermediate"] = "removed"
        end
      end
    rescue StandardError
      @errors += 1
    end

    def helper_return(tp,entry)
      return unless entry
      before,body,result = entry
      current = tp.defined_class.instance_method(tp.method_id)
      same = current == before && RubyVM::InstructionSequence.of(current).equal?(body)
      result["lookup"] = same ? (result["intermediate"] ? "restored" : "same") : "changed"
      value = tp.return_value
      if true.equal?(value) || false.equal?(value) || (Integer === value && value.bit_length <= 256)
        result["value"] = value
      end
    rescue NameError
      result["lookup"] = "removed"
    rescue StandardError
      @errors += 1
    end

    def matcher_body(tp,obj)
      return unless tp.defined_class.equal?(obj.singleton_class.instance_variable_get(:@user_method_defs))
      fields = {"method"=>tp.method_id.to_s,"matcher_name"=>obj.name.to_s,"semantics"=>"unknown","instance_check"=>"unknown"}
      body = RubyVM::InstructionSequence.of(tp.defined_class.instance_method(tp.method_id))
      if body && body.absolute_path && File.file?(body.absolute_path)
        path = File.realpath(body.absolute_path)
        root = File.realpath(Dir.pwd) + "/"
        if path.start_with?(root) && File.expand_path(tp.path) == path
          fields.merge!(GenMatcherTranslation.identity(body.to_a))
          fields["path"] = path.delete_prefix(root)
          fields["sha256"] = Digest::SHA256.file(path).hexdigest
        end
      end
      expected = obj.instance_variable_get(:@expected_as_array)
      if Array === expected && expected.size <= 32
        actual = obj.instance_variable_get(:@actual)
        args = [actual,*expected]
        if Hash === actual && body && (slot = hash_slot(actual,body))
          fields["hash_slot"] = slot
          args = expected
        elsif Array === actual && body && body.to_a[13].grep(Array).any? { |op| op.first == :opt_aref } &&
           (values = array_snapshot(actual))
          fields["array_values"] = values
          args = expected
        elsif Array === actual && body && body.to_a[13].grep(Array).any? { |op| %i[opt_size opt_length opt_empty_p].include?(op.first) } &&
              (length = native_array_length(actual))
          fields["array_length"] = length
          args = expected
        elsif builtin_text?(actual)
          fields["text_metrics"] = [actual.length,actual.bytesize]
          if body && (test = GenText.decode(body.to_a)) && test.first == "value"
            bytes = String.instance_method(:bytes)
            if bytes.owner == String && !bytes.source_location && bytes.original_name == :bytes
              fields["literal_digest"] = Digest::SHA256.hexdigest(test[2].pack("C*"))
              fields["literal_equal"] = actual.bytesize == test[2].size && bytes.bind_call(actual) == test[2]
            end
          end
          args = expected
        end
        fields["inputs"] = args if args.all? { |v| Integer === v && v.bit_length <= 256 }
      end
      fields["result"] = tp.return_value if true.equal?(tp.return_value) || false.equal?(tp.return_value)
      record("matcher_body",fields)
    end

    # CRuby gives the C call and its Ruby caller the same send node ID.
    # Never search deeper frames for a convenient matching line.
    def call_node_id(frames,file,line)
      return unless @prism_parser && defined?(RubyVM::AbstractSyntaxTree) &&
        RubyVM::AbstractSyntaxTree.respond_to?(:node_id_for_backtrace_location)
      return unless frames.size == 2 && frames.all? { |f|
        f.lineno == line && f.absolute_path && File.realpath(f.absolute_path) == file
      }
      ids = frames.map { |frame| RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location(frame) }
      return if ids.all?(&:nil?)
      return -1 unless ids.uniq.size == 1 && Integer === ids.first && ids.first.positive?
      ids.first
    rescue ArgumentError,RuntimeError,NotImplementedError,SystemCallError
      nil
    end

    def observe(tp)
      if @payload_target && tp.event == :return && tp.method_id == :get_first_value &&
         defined?(SQLite3::Database) && tp.defined_class.equal?(SQLite3::Database)
        evidence = GenDbDelta.worker_read(tp,@payload_target)
        record("delivery",evidence) if evidence
        return
      end
      if @delivery && tp.event == :return && (tp.method_id == :serialize || tp.method_id == :deserialize) &&
         defined?(ActiveJob::Core) && tp.defined_class.equal?(ActiveJob::Core)
        job = tp.self
        data = tp.method_id == :serialize ? tp.return_value : tp.binding.local_variable_get(:job_data)
        keys = %w[job_class job_id queue_name arguments executions exception_executions]
        return unless Hash === data && keys.all? { |k| data.key?(k) }
        record("delivery", {"event"=>tp.method_id.to_s,"job_class"=>job.class.name,
          "job_digest"=>Digest::SHA256.hexdigest(job.job_id.to_s),"job_object"=>job.object_id,
          "body_digest"=>(Digest::SHA256.hexdigest(JSON.generate(data)) if @payload_target),
          "attempt"=>data["executions"],"payload_digest"=>Digest::SHA256.hexdigest(JSON.generate(data.values_at(*keys)))})
        return
      end
      if tp.event == :return && tp.method_id == :raw_enqueue &&
         defined?(ActiveJob::Enqueuing) && tp.defined_class.equal?(ActiveJob::Enqueuing)
        job = tp.self
        record("adapter", {"event"=>"raw_enqueue_return","job_class"=>job.class.name,
                           "job_digest"=>Digest::SHA256.hexdigest(job.job_id.to_s),
                           "job_object"=>job.object_id,"attempt"=>job.executions,"enqueued"=>job.successfully_enqueued?})
        return
      end
      if tp.event == :script_compiled
        text = tp.eval_script
        unless text
          @guard_runtime&.compiled(tp.instruction_sequence)
          return
        end
        digest = Digest::SHA256.hexdigest(text)
        fields = {"sha256"=>digest, "bytes"=>text.bytesize}
        seq = tp.instruction_sequence
        counts = Hash.new(0)
        GenSourceAudit.sequences(seq.to_a) do |body|
          body[13].grep(Array).each { |inst| counts[inst.first.to_s] += 1 }
        end
        fields["opcodes"] = counts
        if File.expand_path(tp.path).start_with?(Dir.pwd + "/") && text.bytesize <= 1_000_000
          if GenSourceAudit::EVAL.include?(tp.method_id) && File.file?(tp.path)
            file = File.realpath(tp.path)
            root = File.realpath(Dir.pwd) + "/"
            if file.start_with?(root)
              fields["caller"] = {"path"=>file.delete_prefix(root),"line"=>tp.lineno,
                                  "method"=>tp.method_id.to_s,"sha256"=>Digest::SHA256.file(file).hexdigest}
              id = call_node_id(caller_locations(2,2),file,tp.lineno)
              fields["caller"]["node_id"] = id if id
              frame = @guard_runtime&.current(fields["caller"]["path"],id)
              fields["guard_frame"] = frame if frame
              if id
                context = @guard_runtime&.scope_binding(fields["caller"]["path"],id)
                scope = GenEvalScope.capture(tp,seq,context)
                if scope && scope["code"]
                  @guard_runtime.track_eval(context,scope)
                elsif Hash === context&.at(2)
                  fields["incomplete_binding"] = context.last.fetch("instance")
                end
              end
              fields["scope_input"] = scope if scope
            end
          end
          scan = GenSourceAudit.new
          scan.scan(text, "observed:#{digest}", compiled: seq)
          fields["translation_input"] = {"units"=>scan.units, "pairs"=>scan.proofs.each_with_index.map { |(_,tree,code),i| [tree,code,scan.direct_inputs[i]] }}
        end
        record("dynamic_compile", fields)
      elsif [:matches?, :does_not_match?].include?(tp.method_id) && RSpec.current_example
        obj = tp.self
        dsl = RSpec::Matchers::DSL::Matcher === obj
        return matcher_body(tp,obj) if dsl && tp.defined_class != obj.singleton_class
        fields = {"class"=>obj.class.name, "name"=>(obj.name.to_s if dsl), "method"=>tp.method_id.to_s,
                  "truthy"=>!(false.equal?(tp.return_value) || nil.equal?(tp.return_value)), "semantics"=>"unknown"}
        if dsl && tp.binding.local_variable_defined?(:actual)
          actual = tp.binding.local_variable_get(:actual)
          fields["actual"] = actual if Integer === actual || true.equal?(actual) || false.equal?(actual)
        end
        record("matcher_return", fields)
      end
    rescue StandardError
      @errors += 1
    end

    def subscribe
      return unless defined?(ActiveSupport::Notifications)
      outbox = JSON.parse(ENV["GEN_OUTBOX_TABLE"]) if ENV["GEN_OUTBOX_TABLE"]
      @payload_target = outbox if outbox&.size == 3
      targets = JSON.parse(ENV["GEN_DB_SNAPSHOTS"]) if ENV["GEN_DB_SNAPSHOTS"]
      ActiveSupport::Notifications.subscribe(/\.active_job\z|\Asql\.active_record\z|\A(?:start_)?transaction\.active_record\z/) do |name, _, _, _, payload|
        job = payload[:job]
        fields = {"event"=>name, "exception"=>!!(payload[:exception] || payload[:exception_object])}
        if @delivery && job && name == "perform_start.active_job"
          fields["job_object"] = job.object_id
          fields["attempt"] = job.executions
        end
        fields["aborted"] = !!payload[:aborted] if job
        if job && %w[enqueue.active_job enqueue_at.active_job].include?(name) && job.respond_to?(:successfully_enqueued?)
          fields["attempt"] = job.executions if @delivery
          fields["enqueued"] = job.successfully_enqueued?
          fields["job_object"] = job.object_id
        end
        fields["job_class"] = job.class.name if job
        fields["job_digest"] = Digest::SHA256.hexdigest(job.job_id.to_s) if job
        fields["outcome"] = payload[:outcome].to_s if payload[:outcome]
        if outbox && %w[start_transaction.active_record transaction.active_record].include?(name)
          fields["outbox_rows"] = GenDbDelta.outbox_rows(payload[:connection],outbox,
            reopen:name == "transaction.active_record",fields:fields)
          fields["outbox_target"] = GenDbDelta.digest(outbox)
        end
        if targets && %w[start_transaction.active_record transaction.active_record].include?(name)
          fields["snapshot_digest"] = GenDbDelta.snapshot(payload[:connection],targets)
        end
        if name == "sql.active_record"
          fields["operation"] = payload[:sql].to_s[/\A\s*(SELECT|INSERT|UPDATE|DELETE|BEGIN|COMMIT|ROLLBACK|SAVEPOINT|RELEASE)\b/i,1]&.upcase
          sql = payload[:sql].to_s
          fields["operation"] = "ROLLBACK_TO" if sql.match?(/\A\s*ROLLBACK\s+TO\b/i)
          if %w[SAVEPOINT RELEASE ROLLBACK_TO].include?(fields["operation"])
            name_match = /\A\s*(?:SAVEPOINT|(?:RELEASE|ROLLBACK\s+TO)(?:\s+SAVEPOINT)?)\s+([a-zA-Z_]\w*)\s*;?\s*\z/i.match(sql)
            fields["savepoint_digest"] = Digest::SHA256.hexdigest(name_match[1]) if name_match
          end
          match = /\A\s*(?:INSERT\s+INTO|UPDATE|DELETE\s+FROM)\s+(?:"([A-Za-z_]\w*)"|([A-Za-z_]\w*))(?=\s|\(|\z)/i.match(sql)
          table = match&.captures&.compact&.first
          if table
            if outbox && table == outbox.first && fields["operation"] == "INSERT"
              fields["outbox_rows"] = GenDbDelta.outbox_rows(payload[:connection],outbox,reopen:false,fields:fields)
            end
            fields["table_digest"] = Digest::SHA256.hexdigest(table)
            if ENV["GEN_DB_DELTAS"] == "1" && fields["operation"] == "UPDATE"
              fields.merge!(GenDbDelta.extract(sql,payload[:type_casted_binds]) || {})
            end
            # row_count counts returned records, not affected rows. Do not
            # request a new connection or issue SQL from the subscriber.
            n = payload[:affected_rows]
            source = "payload"
            if n.nil? && defined?(SQLite3::Database)
              raw = payload[:connection]&.instance_variable_get(:@raw_connection)
              if SQLite3::Database === raw
                n = raw.changes
                source = "sqlite_changes"
              end
            end
            if Integer === n && n >= 0
              fields["affected_rows"] = n
              fields["count_source"] = source
            end
          end
          fields["operation"] = "SELECT" if sql.match?(/\A\s*PRAGMA\s+(?:table_info|table_xinfo|index_list|index_info|foreign_key_list)\s*\(/i)
        end
        if name.end_with?(".active_record")
          fields["connection"] = payload[:connection].object_id if payload[:connection]
          fields["transaction"] = payload[:transaction].object_id if payload[:transaction]
        end
        record("notification", fields)
        if @stop_on_commit && name == "transaction.active_record" && fields["outcome"] == "commit" &&
            @payload_target && fields["outbox_rows"] && !payload[:connection].transaction_open?
          record("worker",{"event"=>"producer_stopped"})
          flush_worker
          exit! 73
        end
      rescue StandardError
        @errors += 1
      end
    end

    def start
      plan = ENV["GEN_AUDIT_OUT"].to_s+".guards"
      @guard_runtime = GenGuardRuntime.new(JSON.parse(File.binread(plan))) if ENV["GEN_AUDIT_OUT"] && File.file?(plan)
      @prism_parser = defined?(RubyVM::InstructionSequence) &&
        RubyVM::InstructionSequence.of(method(:call_node_id))&.to_a&.dig(4,:parser) == :prism
      @delivery = ENV["GEN_JOB_DELIVERY"] == "1"
      # Keep placeholders even for unsupported methods, so an inner return
      # cannot consume the enclosing helper's entry. Fibers may interleave.
      stacks = {}.compare_by_identity
      mutations = %i[singleton_method_added singleton_method_removed singleton_method_undefined].freeze
      @mutation_trace = TracePoint.new(:call,:c_call) do |tp|
        if mutations.include?(tp.method_id) && RSpec::Matchers::DSL::Matcher === tp.self
          helper_mutation(tp.self,stacks)
        end
      end
      @trace = TracePoint.new(:script_compiled, :return, :call) do |tp|
        if tp.event != :script_compiled && RSpec::Matchers::DSL::Matcher === tp.self && tp.defined_class.singleton_class?
          fiber = Fiber.current
          if tp.event == :call
            entry = helper_call(tp,caller_locations(1,2)) if RSpec.current_example
            (stacks[fiber] ||= []) << entry
            @mutation_trace.enable if entry && !@mutation_trace.enabled?
          elsif (stack = stacks[fiber])
            helper_return(tp,stack.pop)
            stacks.delete(fiber) if stack.empty?
            @mutation_trace.disable if stacks.empty? && @mutation_trace.enabled?
          end
        end
        observe(tp) unless tp.event == :call
      end
      @trace.enable
    end

    def close(_notification)
      @trace.disable
      @mutation_trace.disable
      @guard_runtime&.close
      File.binwrite(ENV.fetch("GEN_AUDIT_OUT"), JSON.generate(
        "events"=>@events,"errors"=>@errors,"truncated"=>@truncated,
        "examples"=>RSpec.world.all_examples.map { |e| [e.id,e.execution_result.status] }.to_h))
    end
  end
end

if (run = ENV.delete("GEN_WORKER_RUN"))
  RailsFormal::GenAuditHook.start_worker(run,ENV.delete("GEN_WORKER_EXAMPLE"))
else
  RSpec.configure { |c| c.before(:suite) { RailsFormal::GenAuditHook.subscribe } }
  RSpec.configuration.reporter.register_listener(RailsFormal::GenAuditHook, :close)
  RailsFormal::GenAuditHook.start
end
