# frozen_string_literal: true
require "tmpdir"
require "securerandom"

module RailsFormal
  module GenWorkerProcess
    def run_worker(script,*args)
      run_workers([[script,*args]])
    end

    def stop_after_commit(script,*args)
      run_workers([[script,*args]],stop_on_commit:true)
    end

    def run_workers(tasks,stop_on_commit:false)
      example = RSpec.current_example&.id
      raise ArgumentError,"worker requires a payload audit example" unless example && @payload_target
      raise ArgumentError,"invalid workers" unless Array === tasks && tasks.size.between?(1,16) &&
        tasks.all? { |args| Array === args && !args.empty? && args.all?(String) }
      start = @lock.synchronize { @events.length }
      ok = Dir.mktmpdir("gen-worker") do |dir|
        sequence = File.join(dir,"order")
        File.binwrite(sequence,"")
        children = {}
        begin
          tasks.each do |script,*args|
            token = SecureRandom.hex(16)
            path = File.join(dir,"#{token}.json")
            env = {"GEN_WORKER_RUN"=>token,"GEN_WORKER_EXAMPLE"=>example,"GEN_AUDIT_OUT"=>path,
                   "GEN_WORKER_SEQUENCE"=>sequence}
            env["GEN_STOP_COMMIT"] = stop_on_commit ? token : nil
            hook = File.expand_path("gen_audit_hook.rb",__dir__)
            pid = Process.spawn(env,RbConfig.ruby,"-ractive_job","-r",hook,File.realpath(script),*args,
                                in:File::NULL,out:File::NULL,err:File::NULL)
            children[pid] = [token,path]
          end
          deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 60
          events = []
          runs = {}
          bytes = 0
          until children.empty?
            children.keys.each do |pid|
              next unless Process.waitpid(pid,Process::WNOHANG)
              token,path = children.delete(pid)
              return false unless $?.exitstatus == (stop_on_commit ? 73 : 0) && File.file?(path) && (bytes += File.size(path)) <= 16_777_216
              data = JSON.parse(File.binread(path))
              return false unless data.values_at("run","pid","example","errors","truncated") == [token,pid,example,0,false]
              batch = data["events"]
              return false unless Array === batch && batch.size.between?(1,9999) && start + events.size + batch.size < 10_000
              return false unless (batch.last["event"] == "producer_stopped") == stop_on_commit
              runs[token] = [pid,batch.size]
              previous = -1
              batch.each do |e|
                return false unless Hash === e && e["example"] == example && Integer === e["thread"] &&
                  Integer === e["worker_seq"] && e["worker_seq"] > previous
                previous = e["worker_seq"]
                events << e.merge("worker_pid"=>pid,"worker_run"=>token,"thread"=>"#{token}:#{e["thread"]}")
              end
            end
            break if children.empty?
            return false if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
            sleep 0.025
          end
          events.sort_by! { |e| e["worker_seq"] }
          next false unless File.size(sequence) == events.size && events.each_with_index.all? { |e,i| e["worker_seq"] == i }
          @lock.synchronize do
            next false unless @events.length == start
            @events << {"kind"=>"worker","event"=>"worker_batch","example"=>example,"count"=>events.size,"stopped"=>stop_on_commit,
                        "worker_run"=>(runs.keys.first if runs.size == 1),"runs"=>runs}
            @events.concat(events)
            true
          end
        ensure
          children.each_key do |pid|
            begin
              Process.kill("KILL",pid)
            rescue Errno::ESRCH
            ensure
              Process.waitpid(pid)
            end
          end
        end
      end
      ok
    rescue SystemCallError,JSON::ParserError,TypeError,NoMethodError
      false
    ensure
      record("worker",{"event"=>"worker_failed"}) unless ok
    end

    def worker_sequence
      File.open(@sequence_path,"r+b") do |file|
        raise IOError unless file.flock(File::LOCK_EX)
        file.seek(0,IO::SEEK_END)
        index = file.pos
        file.write(".")
        file.flush
        index
      end
    end

    def start_worker(token,example)
      @worker_token = token
      @stop_on_commit = ENV.delete("GEN_STOP_COMMIT") == token
      @worker_example = example
      @sequence_path = ENV.delete("GEN_WORKER_SEQUENCE")
      subscribe
      start
      at_exit { flush_worker }
    end

    def flush_worker
      @trace.disable
      File.open(ENV.fetch("GEN_AUDIT_OUT"),"wb") do |file|
        file.write(JSON.generate("events"=>@events,"errors"=>@errors,"truncated"=>@truncated,
          "run"=>@worker_token,"pid"=>Process.pid,"example"=>@worker_example))
        file.fsync
      end
    end
  end
end
