require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenWaitCycleTest < Minitest::Test
  def alternate_locks
    {"threads"=>[false,true].map do |reverse|
      [%w[a b],%w[c d]].flat_map do |pair|
        x,y = reverse ? pair.reverse : pair
        [["lock",x],["lock",y],["unlock",y],["unlock",x]]
      end
    end}
  end

  def test_alternate_deadlocks
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenAudit.schedule(alternate_locks,dir,5000,nil,wait_catalog:true)
      assert_equal "refuted",report["status"]
      catalog = report.fetch("wait_catalog")
      assert_equal "exhausted",catalog["search"]
      assert_equal [%w[b a],%w[d c]],catalog.fetch("cycles").map { |r| r["wait_cycle"].map { |e| e["key"] } }
      assert_equal [2,10],catalog["cycles"].map { |r| r["trace"].size }
      closure = catalog.fetch("reachability_certificate")
      assert_equal "proved",closure["status"],closure.inspect
      control = File.read(File.join(dir,closure.fetch("file")),encoding:"UTF-8")
      # Keep every wait snapshot but omit a reachable control state.
      omitted = control.sub(/^def controls .*$/) { |line| line.sub(/\(\[1, 0\],\[[^\]]+\],\[\],\[none,none\],\[\],\[\]\),/,"") }
      refute_equal control,omitted
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"omitted_state.lean",omitted)["status"]
      coverage = catalog.fetch("coverage_certificate")
      assert_equal "proved",coverage["status"],coverage.inspect
      assert_equal catalog["states"],coverage.fetch("states")
      proof = File.read(File.join(dir,coverage.fetch("file")),encoding:"UTF-8")
      wrong = proof.sub(/^def catalog .*$/) { |line| line.sub(/\(0,1,\d+\)/,"(0,1,999)") }
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"foreign_lock.lean",wrong)["status"]
      missing = proof.sub(/^def catalog .*$/,"def catalog : List Graph := []")
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"missing.lean",missing)["status"]
      catalog["cycles"].each do |row|
        assert_equal "proved",row.dig("cycle_certificate","status")
        assert_equal "proved",row.dig("trace_certificate","status"),row["trace_certificate"].inspect
        assert_equal "reproduced",row.dig("replay","status")
      end
    end
  end

  def test_catalog_cli_cutoff_does_not_erase_evidence
    Dir.mktmpdir do |dir|
      model = File.join(dir,"model.json")
      File.write(model,JSON.generate(alternate_locks))
      out = File.join(dir,"out")
      capture_io do
        assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--model",model,
                                                "--wait-catalog","--limit","6"])
      end
      doc = JSON.parse(File.read(File.join(out,"audit.json")))
      catalog = doc.fetch("schedule").fetch("wait_catalog")
      assert_equal "unknown",catalog["search"]
      assert_equal "state_limit",catalog["reason"]
      assert_equal "unknown",catalog.dig("coverage_certificate","status")
      assert_equal "unknown",catalog.dig("reachability_certificate","status")
      assert_equal "unknown",doc["whole_program"]
      assert_equal ["reproduced"],catalog["cycles"].map { |row| row.dig("replay","status") }
      assert_equal ["proved"],catalog["cycles"].map { |row| row.dig("trace_certificate","status") }
    end
  end

  def test_wait_catalog_keeps_queued_witnesses_at_cutoff
    catalog = RailsFormal::GenSchedule.new(alternate_locks,limit:6).wait_catalog
    assert_equal "unknown",catalog["search"]
    assert_equal "state_limit",catalog["reason"]
    assert_operator catalog["omitted_transitions"],:>,0
    assert_equal [2],catalog["cycles"].map { |row| row["trace"].size }
  end

  def test_control_exit_does_not_release_transaction
    model = RailsFormal::GenSchedule.new({"threads"=>[[["begin"],["lock","x"]],[["begin"],["rollback"]]]})
    snapshots,controls = [],[]
    assert_equal "exhausted",model.wait_catalog(snapshots:snapshots,controls:controls)["search"]
    assert controls.any? { |pc,locks,tx| pc == [2,0] && locks.empty? && tx == 0 }
    refute controls.any? { |pc,_,tx| pc[0] == 2 && tx != 0 }
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta["resources"])
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir,"transaction.lean",code + "\n" + control)
      assert_equal "proved",check["status"],check["diagnostic"]
    end
  end

  def test_replay_exit_unblocks_next_mutex_owner
    [[["lock","x"]],[["lock","x"],["skip",0]]].each do |first|
      threads = [first,[["lock","x"],["lock","y"]],[["lock","y"],["lock","x"]]]
      model = RailsFormal::GenSchedule.new({"threads"=>threads})
      row = model.wait_catalog.fetch("cycles").first
      assert_equal "deadlock",row.fetch("reason")
      row["trace"] = first.map { |cmd| [0,cmd] } + [[1,threads[1][0]],[2,threads[2][0]]]
      row["state"][:pc][0] = first.size
      assert_equal "reproduced",model.replay(row)["status"]
    end
  end

  def test_control_normal_exit_releases_only_mutexes
    threads = [[["lock","x"],["skip",0]],[["lock","x"],["unlock","x"]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads})
    assert_equal "unclosed_resource",model.explore["reason"]
    snapshots,controls = [],[]
    assert_equal "exhausted",model.wait_catalog(snapshots:snapshots,controls:controls)["search"]
    assert controls.any? { |pc,locks| pc == [2,1] && locks == {"x"=>1} }
    refute controls.any? { |pc,locks| pc[0] == 2 && locks.value?(0) }
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta["resources"])
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"exit.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = proof.sub("p.mutexes.foldl","([] : List Nat).foldl")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"leak.lean",bad)["status"]
    end
  end

  def test_control_fault_propagation
    [[["join",0]], [["save_handle",0,0],["join_saved",0]],
     [["save_poll",0,0]], [["join_branch",0,1]], [["join_poll",0]]].each do |ops|
      threads = [[["raise","TypeError"]],ops + [["skip",0]]]
      model = RailsFormal::GenSchedule.new({"threads"=>threads})
      snapshots,controls = [],[]
      assert_equal "exhausted",model.wait_catalog(snapshots:snapshots,controls:controls)["search"]
      assert controls.any? { |pc,_,_,_,errors| errors == %w[TypeError TypeError] && pc == [1,ops.length+1] }
      code,meta = model.wait_coverage(snapshots,[])
      control,_ = model.wait_control(controls,meta["resources"])
      Dir.mktmpdir do |dir|
        check = RailsFormal::GenAudit.verify(dir,"propagate.lean",code + "\n" + control)
        assert_equal "proved",check["status"],check["diagnostic"]
      end
    end
  end

  def test_control_fault_cleanup_and_rescue
    threads = [[["lock","a"],["raise","ArgumentError"],["unlock","a"]],
               [["guarded_join",0,false,{"ArgumentError"=>1}],["skip",0],["lock","a"],["unlock","a"]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads})
    snapshots,controls = [],[]
    assert_equal "exhausted",model.wait_catalog(snapshots:snapshots,controls:controls)["search"]
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"fault.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = proof.sub("if owner == some i then none else owner","owner")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"leak.lean",bad)["status"]
    end
  end

  def test_control_saved_copy_survives_timeout
    threads = [[["save_handle",1,255],["copy_handle",255,0],["save_poll",1,255],["join_saved",0]],
               [["join",0]]]
    Dir.mktmpdir do |dir|
      report = RailsFormal::GenAudit.schedule({"threads"=>threads},dir,100,nil,wait_catalog:true)
      catalog = report.fetch("wait_catalog")
      assert_equal "exhausted",catalog["search"]
      assert_equal "reproduced",catalog.dig("cycles",0,"replay","status")
      assert_equal "timeout",catalog.dig("cycles",0,"replay","join_polls",0,"outcome")
      cert = catalog.fetch("reachability_certificate")
      assert_equal "proved",cert["status"],cert.inspect
      code = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      wrong = code.sub(/\.joinSaved 1 /,".joinSaved 0 ")
      refute_equal code,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_slot.lean",wrong)["status"]
    end
  end

  def test_control_same_slot_across_workers
    spec = {"threads"=>[0,1].map { |i| [["save_handle",1-i,255],["join_saved",255]] }}
    model = RailsFormal::GenSchedule.new(spec)
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_equal "reproduced",model.replay(report.fetch("cycles").fetch(0))["status"]
    code,meta = model.wait_coverage(snapshots,report["cycles"])
    control,layout = model.wait_control(controls,meta["resources"])
    assert_equal [[0,255],[1,255]],layout.fetch("handle_slots")
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"slots.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = proof.sub(".save 0 1 false",".save 0 0 false")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"collision.lean",bad)["status"]
    end
  end

  def test_control_nil_receiver_stays_unknown
    spec = {"threads"=>[[["save_poll",1,0],["join_saved",0]],[["join",0]]]}
    report = RailsFormal::GenSchedule.new(spec).wait_catalog
    assert_equal "unknown",report["search"]
    assert_equal "nil join receiver",report["reason"]
  end

  def test_control_conditional_failure
    threads = [[["branch_memory","x","==",0,1],["raise","ArgumentError"]],
               [["add","x",1]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_empty report["cycles"]
    terminal = controls.select { |row| row[0]==[2,1] }
    assert terminal.any? { |row| row[4].nil? }
    assert terminal.any? { |row| row[4]&.first == "ArgumentError" }
    code,meta = model.wait_coverage(snapshots,report.fetch("cycles"))
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"conditional_failure.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
    end
  end

  def test_control_memory_interleavings
    threads = [[["branch_memory","x","==",0,1],["add","y",7]],
               [["add","x",1]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0,"y"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_empty report["cycles"]
    assert_equal [0,7],controls.select { |row| row[0]==[2,1] }.map { |row| row[5].fetch("y") }.uniq.sort
    code,meta = model.wait_coverage(snapshots,report.fetch("cycles"))
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"memory_interleavings.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
    end
  end

  def test_closed_but_unreachable_memory_branch_is_rejected
    model = RailsFormal::GenSchedule.new({"threads"=>[[["branch_memory","x","==",0,1],["add","x",1]]],
                                          "memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_equal [[0],[1],[2]],controls.map(&:first)
    # A disjoint component is closed under step, but x cannot start at 99.
    [0,2].each do |pc|
      forged = controls.fetch(pc).dup
      forged[5] = {"x"=>99}
      forged[7,2] = [pc.zero? ? 0 : 3,0]
      controls << forged
      snapshots << []
    end
    code,meta = model.wait_coverage(snapshots,[])
    control,info = model.wait_control(controls,meta.fetch("resources"))
    assert_includes info.fetch("memory_branches").first["value_next_pc"],[99,2]
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir,"unreachable.lean",code+"\n"+control)
      assert_equal "unknown",check["status"],check.inspect[0,300]
    end
  end

  def test_branch_before_or_after_writer_controls_lock_cycle
    threads = [[["branch_memory","x","==",0,4],["lock","a"],["lock","b"],["unlock","b"],["unlock","a"]],
               [["add","x",1],["lock","b"],["lock","a"],["unlock","a"],["unlock","b"]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_equal 1,report.fetch("cycles").size
    cycle = report.fetch("cycles").first
    assert_equal "reproduced",model.replay(cycle)["status"]
    reordered = cycle["trace"].sort_by { |_,cmd| cmd.first=="add" ? 0 : 1 }
    assert_equal "unknown",model.replay(cycle.merge("trace"=>reordered))["status"]
    code,meta = model.wait_coverage(snapshots,report.fetch("cycles"))
    control,info = model.wait_control(controls,meta.fetch("resources"))
    assert_equal [{"worker"=>0,"pc"=>0,"cell"=>"x","value_next_pc"=>[[0,1],[1,5]]}],info["memory_branches"]
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"branch_race.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      altered = proof.sub("[(0,1),(1,5)]","[(0,1)]")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"missing_branch.lean",altered)["status"]
      extra = proof.sub("[(0,1),(1,5)]","[(0,1),(1,5),(2,1)]")
      refute_equal proof,extra
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"invented_branch.lean",extra)["status"]
    end
  end

  def test_control_memory_cycle
    threads = [[["branch_memory","x","==",0,2],["lock","a"],["lock","b"]],
               [["lock","b"],["lock","a"]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_equal 1,report.fetch("cycles").length
    code,meta = model.wait_coverage(snapshots,report.fetch("cycles"))
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"memory_cycle.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      assert_equal "reproduced",model.replay(report.fetch("cycles").first)["status"]
    end
  end

  def test_control_shared_memory
    threads = [[["read","x",3],["inc",2,3],["write","x",3],["branch_memory","x",">=",2,1],["add","x",7]],
               [["add","y",-1]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0,"y"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_empty report["cycles"]
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"shared_memory.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad_branch = proof.sub(".branchMemory 0 5 (2) 1",".branchMemory 0 2 (2) 1")
      refute_equal proof,bad_branch
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"lost_shared_memory_branch.lean",bad_branch)["status"]
      bad_inc = proof.sub(".inc 0 (2)",".inc 0 (3)")
      refute_equal proof,bad_inc
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed_shared_memory_inc.lean",bad_inc)["status"]
    end
  end

  def test_control_branch_on_copied_poll
    threads = [[["save_poll",1,0],["copy_handle",0,1],["branch_saved",1,1],["join_saved",1]],
               [["add","x",1]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_empty report["cycles"]
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta["resources"])
    refute_nil control
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"poll.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = proof.sub(".branchSaved 1 1",".branchSaved 1 0")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"lost_branch.lean",bad)["status"]
    end
  end

  def test_control_waits_bind_transaction_ownership_and_polls
    spec = {"threads"=>[[["begin"],["join",1],["commit"]],
                        [["join_poll",0],["db_add","x",2]]],"db"=>{"x"=>0}}
    model = RailsFormal::GenSchedule.new(spec)
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_equal 1,report["cycles"].size
    assert_equal "reproduced",model.sqlite_replay(report["cycles"].first)["status"]
    code,meta = model.wait_coverage(snapshots,report["cycles"])
    control,_ = model.wait_control(controls,meta["resources"])
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"mixed.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      changed = proof.sub(/^def threads .*$/) { |line| line.sub(/\.access \d+/,".move 0") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"no_writer.lean",changed)["status"]
    end
  end

  def test_simultaneous_cycles_require_a_shared_reachable_snapshot
    threads = [[["join",1]],[["join",0]],[["add","v",1],["join",3]],[["join",2]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"v"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    cycles = report.fetch("cycles")
    assert_equal [[0,1],[2,3]],cycles.map { |r| r["wait_cycle"].map { |e| e["waiter"] } }
    assert_equal "reproduced",model.replay(cycles.last).dig("components_probe","status")
    code,meta = model.wait_coverage(snapshots,cycles)
    assert_equal [[0],[0,1]],meta["active_cycle_sets"]
    control,_ = model.wait_control(controls,meta.fetch("resources"))
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      check = RailsFormal::GenAudit.verify(dir,"simultaneous.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      assert_includes proof,"theorem cycleSetReachableIff"
      ["[[0]]","[[0], [0, 1], [1]]","[[0], [0, 1], [0]]"].each_with_index do |sets,i|
        changed = proof.sub("[[0], [0, 1]]",sets)
        refute_equal proof,changed
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_set_#{i}.lean",changed)["status"]
      end
    end
  end

  def test_branch_selects_mutually_exclusive_reachable_cycles
    threads = [[["branch_memory","x","==",0,1],["join",1],["join",2]],
               [["join",0]],[["join",0]],[["add","x",1]]]
    model = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    cycles = report.fetch("cycles")
    assert_equal [[0,1],[0,2]],cycles.map { |row| row["wait_cycle"].map { |e| e["waiter"] }.sort }.sort
    cycles.each do |row|
      assert_equal "reproduced",model.replay(row)["status"]
      refute row.key?("wait_components")
    end
    code,meta = model.wait_coverage(snapshots,cycles)
    assert_equal [[],[0],[1]],meta["active_cycle_sets"].sort
    control,_ = model.wait_control(controls,meta.fetch("resources"))
    Dir.mktmpdir do |dir|
      proof = code + "\n" + control
      assert_includes proof,"theorem listedCycleReachable"
      check = RailsFormal::GenAudit.verify(dir,"alternatives.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
    end
  end

  def test_catalog_rejects_cycle_in_unreferenced_snapshot
    model = RailsFormal::GenSchedule.new({"threads"=>[[["join",1]],[["add","x",1]]],"memory"=>{"x"=>0}})
    snapshots,controls = [],[]
    report = model.wait_catalog(snapshots:snapshots,controls:controls)
    assert_equal "exhausted",report["search"]
    assert_empty report["cycles"]
    code,meta = model.wait_coverage(snapshots,[])
    control,_ = model.wait_control(controls,meta.fetch("resources"))
    proof = code + "\n" + control
    # The extra graph is internally consistent but has no corresponding state.
    ring = "[(0,1,0),(1,0,0)]"
    forged = proof.sub("def catalog : List Graph := []","def catalog : List Graph := [#{ring}]")
    forged = forged.sub(/^(def snapshots : List Snapshot := .*?)\]$/) { "#{$1},(#{ring},[0,0])]" }
    assert_includes forged,"(#{ring},[0,0])"
    Dir.mktmpdir do |dir|
      good = RailsFormal::GenAudit.verify(dir,"real_graphs.lean",proof)
      assert_equal "proved",good["status"],good["diagnostic"]
      standalone = forged.sub(control,"")
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"phantom_snapshot.lean",standalone)["status"]
      bad = RailsFormal::GenAudit.verify(dir,"phantom_cycle.lean",forged)
      assert_equal "unknown",bad["status"],bad.inspect[0,300]
    end
  end

  def test_acyclic_wait_coverage
    graph = RailsFormal::GenSchedule.new({"threads"=>[[["join",1]],[["join",2]],[["add","x",1]]],"memory"=>{"x"=>0}})
    states = []
    report = graph.wait_catalog(snapshots:states)
    assert_empty report["cycles"]
    code,meta = graph.wait_coverage(states,[])
    assert_equal report["states"],meta["states"]
    assert_equal [2,1,0],graph.wait_ranks(states.first)
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir,"chain.lean",code)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = code.sub("[2, 1, 0]","[1, 1, 0]")
      refute_equal code,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"tied.lean",bad)["status"]
    end
  end

  def test_wait_catalog_expands_partial_deadlocks
    threads = [[["join",1]],[["join",0]],[["add","v",1],["join",3]],[["join",2]]]
    catalog = RailsFormal::GenSchedule.new({"threads"=>threads,"memory"=>{"v"=>0}}).wait_catalog
    assert_equal "exhausted",catalog["search"]
    assert_equal [[0,1],[2,3]],catalog["cycles"].map { |r| r["wait_cycle"].map { |e| e["waiter"] } }
    assert_equal [0,1],catalog["cycles"].map { |r| r["trace"].size }
  end

  def test_dependent_runtime_mutex_and_join
    spec = {"threads"=>[[["lock","x"],["join",1],["unlock","x"]],[["join",0]],
      [["lock","x"],["unlock","x"]],[["join",2]],[["join_poll",0]]]}
    graph = RailsFormal::GenSchedule.new(spec)
    result = graph.explore
    probe = graph.replay(result).fetch("dependent_probe")
    assert_equal "reproduced",probe["status"]
    assert_equal %w[mutex join],probe.fetch("edges").map { |e| e["kind"] }
    assert_equal [[2,0],[3,2]],probe["edges"].map { |e| e.values_at("waiter","owner") }
    result["wait_dependents"].last.merge!("owner"=>0,"key"=>0)
    assert_equal "unknown",graph.replay(result).dig("dependent_probe","status")
    result["wait_dependents"].pop
    assert_equal "unknown",graph.replay(result).dig("dependent_probe","status")
  end

  def test_dependent_saved_reference_uses_trace
    threads = [[["lock","m"],["join",1]],[["lock","m"]],
               [["save_handle",0,4],["copy_handle",4,5],["join_saved",5]]]
    graph = RailsFormal::GenSchedule.new({"threads"=>threads})
    result = graph.explore
    # Schedule the independent handle copies before the cycle closes.
    result["trace"] = threads[2].take(2).map { |cmd| [2,cmd] } + result.fetch("trace")
    result["wait_dependents"] = [{"waiter"=>2,"owner"=>0,"kind"=>"join","key"=>0}]
    result["state"][:polls] = {2*256+5=>1}
    assert_equal "reproduced",graph.replay(result).dig("dependent_probe","status")
    result.delete("wait_dependents")
    assert_equal "unknown",graph.replay(result).dig("dependent_probe","status")
  end

  def test_sqlite_dependent_on_join_cycle
    spec = {"threads"=>[[["begin"],["join",1],["commit"]],[["join",0]],
      [["begin"],["commit"]],[["join",2]]]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      probe = result.dig("sqlite_replay","dependent_probe")
      assert_equal "reproduced",probe&.fetch("status"),result.inspect[0,500]
      assert_equal %w[transaction join],probe.fetch("edges").map { |e| e["kind"] }
    end
  end

  def test_component_partition_against_bounded_walks
    ids = (0...4).to_a
    # Each worker has three other possible owners, or a nonblocking poll.
    ids.repeated_permutation(ids.size) do |targets|
      threads = targets.each_with_index.map do |owner,i|
        [owner == i ? ["join_poll",(i+1)%4] : ["join",owner]]
      end
      graph = RailsFormal::GenSchedule.new({"threads"=>threads})
      expected = {}
      ids.each do |i|
        node = i
        4.times { node = targets.fetch(node) }
        next if targets[node] == node
        ring = []
        4.times { ring << node; node = targets.fetch(node) }
        (expected[ring.uniq.sort] ||= []) << i
      end
      groups = graph.wait_components(graph.initial_state)
      actual = groups.to_h do |g|
        [g["cycle"].map { |e| e["waiter"] }.sort,
         (g["cycle"] + g["dependents"]).map { |e| e["waiter"] }.sort]
      end
      assert_equal expected,actual,targets.inspect
      assert_equal expected.size,groups.size
    end
  end

  def test_simultaneous_components
    targets = [3,2,1,4,3,0,6,1]
    threads = targets.each_with_index.map { |owner,i| i == 6 ? [["join_poll",1]] : [["join",owner]] }
    spec = {"threads"=>threads}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      groups = result.fetch("wait_components")
      assert_equal [[3,4],[1,2]],groups.map { |g| g["cycle"].map { |e| e["waiter"] } }
      assert_equal [[0,5],[7]],groups.map { |g| g["dependents"].map { |e| e["waiter"] } }
      assert_equal result["wait_cycle"],groups.first["cycle"]
      assert_equal "proved",result.dig("components_certificate","status"),result["components_certificate"].inspect
      assert_equal "reproduced",result.dig("replay","components_probe","status")
      proof = File.read(File.join(dir,"wait_components.lean"),encoding:"UTF-8")
      # Redirect a dependent into the other closed component. Union closure alone cannot detect it.
      forged = proof.sub("(7,1)","(7,3)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"cross.lean",forged)["status"]
      groups.pop
      assert_equal "unknown",RailsFormal::GenSchedule.new(spec).replay(result).dig("components_probe","status")
    end
  end

  def test_transitive_waiters_exclude_poll_and_disjoint_cycle
    targets = [1,0,3,1,2,0,7,6]
    threads = targets.each_with_index.map { |owner,i| [[i == 5 ? "join_poll" : "join",owner]] }
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule({"threads"=>threads},dir,5000)
      assert_equal "reproduced",result.dig("replay","status")
      assert_equal [[0,1],[1,0]],result.fetch("wait_cycle").map { |e| e.values_at("waiter","owner") }
      extra = result.fetch("wait_dependents")
      assert_equal extra,result.dig("replay","dependent_probe","edges")
      assert_equal [[3,1],[2,3],[4,2]],extra.map { |e| e.values_at("waiter","owner") }
      assert_equal "proved",result.dig("dependent_certificate","status"),result["dependent_certificate"].inspect
      proof = File.read(File.join(dir,"wait_dependents.lean"),encoding:"UTF-8")
      altered = proof.sub("(3,1)","(3,2)")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"disconnected.lean",altered)["status"]
      queues = targets.map { Queue.new }
      workers = []
      targets.each_with_index do |owner,i|
        workers << Thread.new { queues[i].pop; workers.fetch(owner).join(0) if !queues[i].closed? }
      end
      extra.reverse_each do |edge|
        id = edge.fetch("waiter")
        queues[id] << true
        assert_nil workers[id].value
      end
    ensure
      queues&.each(&:close)
      workers&.each(&:join)
    end
  end

  def test_maximum_cycle_certificate
    graph = RailsFormal::GenSchedule.new({"threads"=>[[["join",1]],[["join",0]]]})
    edges = 128.times.map { |i| {"waiter"=>i,"owner"=>(i+1)%128} }
    Dir.mktmpdir do |dir|
      cert = RailsFormal::GenAudit.verify(dir,"large.lean",graph.cycle_lean(edges))
      assert_equal "proved",cert["status"],cert["diagnostic"]
    end
  end

  def test_partial_cycle_future_advances
    spec = {"threads"=>[[["join",1]],[["join",0]],[["add","count",1]]],"memory"=>{"count"=>0}}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "deadlock",result["reason"]
      assert_equal "reproduced",result.dig("replay","status")
      assert_equal "proved",result.dig("cycle_certificate","status")
      proof = File.read(File.join(dir,"wait_cycle.lean"),encoding:"UTF-8")
      assert_includes proof,"theorem futureAdvances"
      proof << <<~LEAN
        example (n : Nat) : WaitGraph.Respects pending (List.replicate n 2) := by
          rw [futureAdvances]
          simp [pending]
        example : ¬ WaitGraph.Respects pending [2,2,1] := by
          rw [futureAdvances]
          simp [pending]
      LEAN
      check = RailsFormal::GenAudit.verify(dir,"future.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      forged = proof.sub("(1,0)","(1,2)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"open_chain.lean",forged)["status"]
    end
  end

  def test_partial_deadlock
    tasks = %w[a b c].zip(%w[b c a]).map do |x,y|
      [["lock",x],["lock",y],["unlock",y],["unlock",x]]
    end
    spec = {"threads"=>tasks + [[["add","count",1]]*10],"memory"=>{"count"=>0}}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "deadlock",r["reason"]
      assert_equal 3,r["trace"].size
      assert_equal [[0,1],[1,2],[2,0]],r["wait_cycle"].map { |e| e.values_at("waiter","owner") }
      assert_equal "reproduced",r.dig("replay","status")
      assert_equal "proved",r.dig("cycle_certificate","status")
      assert_equal "refuted",r["status"]
      graph = RailsFormal::GenSchedule.new(spec)
      r["wait_cycle"].last["owner"] = 3
      assert_equal "unknown",graph.replay(r)["status"]
      broken = graph.cycle_lean(r["wait_cycle"])
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"broken.lean",broken)["status"]
    end
  end

  def test_contention_and_recursive_lock
    guard = [["lock","x"],["unlock","x"]]
    graph = RailsFormal::GenSchedule.new({"threads"=>[guard,guard]})
    assert_equal "checked",graph.explore["status"]
    recursive = RailsFormal::GenSchedule.new({"threads"=>[[["lock","x"],["lock","x"]]]})
    assert_equal "unknown",recursive.replay(recursive.explore)["status"]
  end

  def test_transaction_and_mutex
    spec = {"threads"=>[[["begin"],["lock","x"],["unlock","x"],["commit"]],
                         [["lock","x"],["begin"],["commit"],["unlock","x"]]]}
    r = RailsFormal::GenSchedule.new(spec).explore
    assert_equal %w[mutex transaction],r.fetch("wait_cycle").map { |e| e["kind"] }
  end

  def test_stale_write_replay
    op = [["read","x"],["inc",3],["write","x"]]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule({"threads"=>[op,op],"memory"=>{"x"=>4}},dir,5000)
      assert_equal "stale_write",r["reason"]
      assert_equal "reproduced",r.dig("replay","status")
      assert_equal 7,r.dig("replay","memory","x")
    end
  end
end
