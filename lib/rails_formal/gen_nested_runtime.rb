# frozen_string_literal: true
require "tmpdir"
require "json"
require "rbconfig"

module RailsFormal
  module GenNestedRuntime
    module_function

    def check_samples(text,samples,arity,dir,id)
      unknown = {"status"=>"unknown","reason"=>"invalid_observations"}
      return unknown unless Array === samples && !samples.empty?
      claims = samples.each_with_index.map do |sample,i|
        return unknown unless Array === sample && sample.size == 2
        inputs, observed = sample
        return unknown unless Array === inputs && inputs.size == arity && inputs.all?(Integer) &&
          (observed == true || observed == false)
        args = inputs.map { |v| "(#{v})" }.join(" ")
        "theorem observedReturn#{i} : nestedModel #{args} = some #{observed} := by\n" \
          "  rw [nestedMatcherTranslation]\n  decide"
      end
      GenAudit.verify(dir,"nested_observations_#{id}.lean",text + "\n" + claims.join("\n") + "\n")
    end

    def observe(root,rows,certificates,dir)
      plan = rows.each_with_index.filter_map do |row,i|
        next unless row["iseq_digest"]
        entry = row.slice("sha256_source","location","iseq_digest","captures","name").merge("id"=>i)
        unless row["eval_site"]
          file = File.realpath(File.join(root,row.fetch("path")))
          next unless file.start_with?(root + "/")
          entry["file_path"] = file
        end
        entry
      end
      # Identical candidate bodies at multiple sites do not identify a caller.
      unique = plan.group_by { |r| r.except("id") }.values.select(&:one?).flatten
      Dir.mktmpdir do |tmp|
        path = File.join(tmp,"plan.json")
        File.binwrite(path,JSON.generate(unique))
        env = {"GEN_NESTED_PLAN"=>path,"RAILS_ENV"=>"test","RACK_ENV"=>"test","SPEC_OPTS"=>nil}
        cmd = [RbConfig.ruby]
        if File.file?(File.join(root,"Gemfile"))
          env["BUNDLE_GEMFILE"] = File.join(root,"Gemfile")
          cmd << "-rbundler/setup"
        end
        target = File.directory?(File.join(root,"spec")) ? "spec" : "."
        cmd.concat(["-S","rspec","--require",File.expand_path("gen_nested_trace.rb",__dir__),target])
        pid = Process.spawn(env,*cmd,chdir:root,in:File::NULL,out:File::NULL,err:File::NULL)
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 300
        until Process.waitpid(pid,Process::WNOHANG)
          if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
            Process.kill("KILL",pid)
            Process.waitpid(pid)
            return {"status"=>"unknown","reason"=>"timeout"}
          end
          sleep 0.1
        end
        code = $?.exitstatus
        return {"status"=>"unknown","exit_code"=>code} unless code == 0
        events = JSON.parse(File.binread(path+".events"))
        unique.each do |entry|
          id = entry.fetch("id")
          results = events[id.to_s]
          if Array === results && results.include?([])
            rows[id]["execution"] = "unknown"
            rows[id]["observation_check"] = {"status"=>"unknown","reason"=>"incomplete_returns"}
            next
          end
          next unless Array === results && results.all? { |v| Array === v && v.size == 2 && [true,false].include?(v.last) }
          rows[id]["execution"] = results.empty? ? "compiled_only" : "returned"
          rows[id]["returns"] = results.map(&:last)
          next if results.empty?
          rows[id]["samples"] = results
          next unless rows[id]["status"] == "proved"
          rows[id]["observation_check"] = check_samples(certificates.fetch(id),results,entry["captures"].size+1,dir,id)
        end
        {"status"=>"observed","exit_code"=>code,"ambiguous_sites"=>plan.size-unique.size}
      end
    rescue SystemCallError, JSON::ParserError
      {"status"=>"unknown","reason"=>"observation_failed"}
    end
  end
end
