require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDeliveryWitnessTest < Minitest::Test
  def spec(mode,worker)
    {"jobs"=>["mail"],"publication"=>mode,"db"=>{"balance"=>10},
     "threads"=>[[["begin"],["db_add","balance",7],["enqueue","mail"],["commit"]],
                 [["publish","mail",["crash","ok"]],["publish","mail",["ok"]]],
                 [[worker,"mail",["crash","ok"]],[worker,"mail",["ok"]]]]}
  end

  def test_commit_and_crash_paths
    [["callback","once","lost_job",0],["outbox","attempt","duplicate_effect",2],
     ["outbox","once","delivered",1]].each do |mode,worker,reason,count|
      Dir.mktmpdir do |dir|
        model = spec(mode,worker)
        r = RailsFormal::GenAudit.schedule(model,dir,5000)
        w = r.fetch("delivery_witness")
        assert_equal reason,w["reason"]
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal "reproduced",w.dig("sqlite","status"),w.inspect
        assert_includes w.dig("sqlite","exit_codes"),73
        assert_equal 17,w.dig("sqlite","db","balance")
        assert_equal count,w.dig("sqlite","effects","mail")
        if reason == "delivered"
          aj = w.fetch("sqlite").fetch("active_job")
          assert_equal "reproduced",aj["status"]
          assert_equal 2,aj["attempts"]
          assert_equal 1,aj["job_ids"]
          assert_equal 2,w["trace"].count { |event| event[2] == "crash" }
          original = File.read(File.join(dir,w["certificate"]["file"]))
          wrong = original.gsub(/^(def start := .*?)$/) { |line| line.gsub(".once ", ".attempt ") }
          refute_equal original,wrong
          assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",wrong)["status"]
        end
      end
    end
  end
  def test_rollback_discards_staged_job_and_retry_is_not_an_effect
    model = spec("outbox","once")
    model["threads"][0].insert(1,["savepoint"],["enqueue","mail"],["db_add","balance",20],["rollback_to"])
    model["threads"][1] = [["publish","mail",["crash"]],["recover","mail"]]
    model["threads"][2] = [["attempt","mail",["retry"]],["once","mail",["ok"]]]
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "delivered",w["reason"]
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal 2,w.dig("sqlite","active_job","attempts")
      assert_equal 1,w.dig("sqlite","active_job","job_ids")
      assert_equal 17,w.dig("sqlite","db","balance")
      assert_equal 1,w.dig("sqlite","effects","mail")
    end
  end
  def test_new_callback_created_after_worker_restart_is_still_live
    model = {"publication"=>"callback","jobs"=>%w[first later],"threads"=>[
      [["enqueue","first"],["once","first",["crash"]],["once","first",["ok"]],
       ["begin"],["enqueue","later"],["commit"]]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "delivery_incomplete",w["reason"]
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "callback",w.dig("sqlite","queue","later")
    end
  end
  def test_multiple_active_jobs_preserve_identity_across_restart
    spec = {"jobs"=>%w[first second],"threads"=>[
      [["enqueue","first"],["enqueue","second"],["once","first",["crash"]],
       ["once","second",["ok"]],["once","first",["ok"]]]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal [1,1],w.dig("sqlite","effects").values_at("first","second")
      assert_equal ["reproduced","test",3,2],w.dig("sqlite","active_job").values_at("status","adapter","attempts","job_ids")
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      assert_includes proof,"theorem stableAck"
      assert_includes proof,"theorem endlessCrash"
      assert_includes proof,"theorem permanentDrop"
      assert_includes proof,"theorem ackRequiresSuccess"
      false_ack = proof.sub("(fun _ => .crash) (n+1) = (.pending,1)", "(fun _ => .crash) (n+1) = (.ack,1)")
      refute_equal proof,false_ack
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"false_ack.lean",false_ack)["status"]
    end
  end
end
