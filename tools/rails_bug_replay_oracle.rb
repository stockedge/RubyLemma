#!/usr/bin/env ruby
# frozen_string_literal: true

# Deterministic real ActiveRecord + SQLite bug replay oracle for action-ddmin.
# Supports two real-bug-derived targets with buggy vs fixed differential modes:
#   1. bug:leave_approval_stale_read_toctou
#      - Missing owner.lock!/request.lock! stale-read TOCTOU approval race
#        (matched constructively in Rails.RelationalSqlRefinement.unlocked_toctou_race_exists)
#        vs fixed transaction-locked re-evaluation (RailsLeaveRequestsController#approve).
#   2. bug:osem_registration_limit_toctou
#      - Real openSUSE/osem @ 88e51877fd10fe6c5c6818ecfaac07b315ec88de
#        Registration#registration_limit_not_exceed (app/models/registration.rb:30,63-67)
#        without Conference row lock vs fixed Conference.lock re-check.

ROOT = File.expand_path("..", __dir__)
ENV.delete("BUNDLE_FORCE_RUBY_PLATFORM")
ENV.delete("BUNDLE_FROZEN")
ENV["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")

require "bundler/setup"
require "active_record"
require "json"
require "optparse"

require_relative "../rails_example/app/verified/paid_leave"
require_relative "../rails_example/app/verified/authorization"

mode = "buggy"
explicit_bug = nil
parser = OptionParser.new do |opts|
  opts.on("--mode MODE", "buggy or fixed") { |v| mode = v }
  opts.on("--bug NAME", "optional expected bug property") { |v| explicit_bug = v }
end
parser.parse!(ARGV)
raise ArgumentError, "invalid --mode #{mode.inspect}" unless %w[buggy fixed].include?(mode)

artifact_path = ARGV.fetch(0)
artifact = JSON.parse(File.read(artifact_path))
property = artifact.fetch("property")
if explicit_bug && explicit_bug != property
  raise ArgumentError, "artifact property #{property.inspect} does not match --bug #{explicit_bug.inspect}"
end
actions = artifact.dig("trace", "actions")
raise ArgumentError, "trace.actions must be an array" unless actions.is_a?(Array)

if actions.empty?
  puts JSON.generate("status" => "not_reproduced")
  exit 0
end

ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
ActiveRecord::Migration.verbose = false

def replay_leave_toctou(actions, total_days, mode)
  ActiveRecord::Schema.define do
    create_table :employees, force: true do |t|
      t.string :name, null: false
      t.string :role_kind, null: false
      t.string :department, null: false
      t.integer :tenure_months, null: false
      t.integer :annual_leave_total, null: false
      t.integer :leave_used, null: false, default: 0
    end
    create_table :leave_requests, force: true do |t|
      t.integer :employee_id, null: false
      t.integer :requested_days, null: false
      t.string :request_key
      t.integer :approved_by_id
    end
    add_index :leave_requests, %i[employee_id request_key], unique: true,
              where: "request_key IS NOT NULL", name: "idx_leave_requests_idempotency"
    create_table :leave_audit_logs, force: true do |t|
      t.string :event, null: false
      t.integer :actor_id, null: false
      t.integer :employee_id, null: false
      t.integer :request_id
    end
  end

  emp_klass = Class.new(ActiveRecord::Base) do
    self.table_name = "employees"
    def to_party
      role = case role_kind
             when "manager" then Authorization::Role::Manager.new(department)
             when "admin" then Authorization::Role::Admin.new
             else Authorization::Role::Member.new(department)
             end
      Authorization::LeaveParty.new(id, role)
    end
  end
  req_klass = Class.new(ActiveRecord::Base) { self.table_name = "leave_requests" }
  audit_klass = Class.new(ActiveRecord::Base) { self.table_name = "leave_audit_logs" }

  emp_klass.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                    tenure_months: 12, annual_leave_total: total_days, leave_used: 0)
  emp_klass.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                    tenure_months: 60, annual_leave_total: 20, leave_used: 0)
  policy = PaidLeave::LeavePolicy.new(5, 6, false)

  worker_reads = {}
  request_map = {}
  next_req_id = 1
  states = []

  actions.each_with_index do |action, idx|
    return { "status" => "not_reproduced" } unless action.is_a?(Hash)

    step_status = 200
    case action["type"]
    when "noop_audit"
      step_status = 200
    when "create_request"
      actor_id = action["actor_id"]
      employee_id = action["employee_id"]
      req_key_slot = action["request_id"]
      days = action["days"]
      unless [1, 10].include?(actor_id) && employee_id == 1 &&
          req_key_slot.is_a?(Integer) && days.is_a?(Integer) && days.positive?
        return { "status" => "not_reproduced" }
      end
      actor = emp_klass.find(actor_id)
      owner = emp_klass.find(employee_id)
      unless Authorization.authorize_leave(actor.to_party, Authorization::LeaveAction::Request.new, owner.to_party)
        step_status = 403
      else
        decision = PaidLeave.evaluate_leave_request(owner.annual_leave_total, owner.leave_used, days, owner.tenure_months, policy)
        if decision.instance_of?(PaidLeave::LeaveDecision::Approved)
          ActiveRecord::Base.transaction do
            row = req_klass.create!(id: next_req_id, employee_id: owner.id, requested_days: days,
                                    request_key: "key-#{req_key_slot}-#{idx}")
            request_map[req_key_slot] = row.id
            next_req_id += 1
            audit_klass.create!(event: "leave_requested", actor_id: actor.id, employee_id: owner.id, request_id: row.id)
          end
          step_status = 201
        else
          step_status = 422
        end
      end
    when "read_check"
      worker = action["worker"]
      actor_id = action["actor_id"]
      req_slot = action["request_id"]
      unless [0, 1].include?(worker) && actor_id == 10 && request_map.key?(req_slot)
        return { "status" => "not_reproduced" }
      end
      db_req = req_klass.find(request_map.fetch(req_slot))
      actor = emp_klass.find(actor_id)
      owner = emp_klass.find(db_req.employee_id)
      if !db_req.approved_by_id.nil?
        step_status = 200
      elsif !Authorization.authorize_leave(actor.to_party, Authorization::LeaveAction::Approve.new, owner.to_party)
        step_status = 403
      else
        decision = PaidLeave.evaluate_leave_request(owner.annual_leave_total, owner.leave_used,
                                                    db_req.requested_days, owner.tenure_months, policy)
        if decision.instance_of?(PaidLeave::LeaveDecision::Approved)
          worker_reads[worker] = { req_db_id: db_req.id, actor_id: actor.id, owner_id: owner.id,
                                   observed_used: owner.leave_used }
          step_status = 200
        else
          step_status = 422
        end
      end
    when "commit_approve"
      worker = action["worker"]
      actor_id = action["actor_id"]
      req_slot = action["request_id"]
      snapshot = worker_reads.delete(worker)
      unless [0, 1].include?(worker) && snapshot && snapshot[:actor_id] == actor_id &&
          request_map[req_slot] == snapshot[:req_db_id]
        return { "status" => "not_reproduced" }
      end

      ActiveRecord::Base.transaction do
        db_req = req_klass.lock.find(snapshot[:req_db_id])
        owner = emp_klass.lock.find(snapshot[:owner_id])
        if mode == "fixed"
          if !db_req.approved_by_id.nil?
            step_status = 200
          else
            decision = PaidLeave.evaluate_leave_request(owner.annual_leave_total, owner.leave_used,
                                                        db_req.requested_days, owner.tenure_months, policy)
            if decision.instance_of?(PaidLeave::LeaveDecision::Approved)
              owner.update!(leave_used: owner.leave_used + db_req.requested_days)
              db_req.update!(approved_by_id: actor_id)
              audit_klass.create!(event: "leave_approved", actor_id: actor_id, employee_id: owner.id, request_id: db_req.id)
              step_status = 200
            else
              audit_klass.create!(event: "leave_approval_rejected", actor_id: actor_id, employee_id: owner.id, request_id: db_req.id)
              step_status = 422
            end
          end
        else
          # Buggy path: stale-read check was evaluated prior to transaction lock; commit blindly updates leave_used.
          if !db_req.approved_by_id.nil?
            step_status = 200
          else
            owner.update!(leave_used: owner.leave_used + db_req.requested_days)
            db_req.update!(approved_by_id: actor_id)
            audit_klass.create!(event: "leave_approved", actor_id: actor_id, employee_id: owner.id, request_id: db_req.id)
            step_status = 200
          end
        end
      end
    else
      return { "status" => "not_reproduced" }
    end

    owner = emp_klass.find(1)
    states << {
      "step" => idx + 1,
      "type" => action["type"],
      "status" => step_status,
      "leave_used" => owner.leave_used,
      "annual_leave_total" => owner.annual_leave_total
    }
  end

  violated = emp_klass.where("leave_used > annual_leave_total").exists?
  if violated
    {
      "status" => "violation",
      "failure_signature" => "bug:leave_approval_stale_read_toctou",
      "trace" => { "actions" => actions, "states" => states },
      "replay" => { "status" => "reproduced", "provenance" => "rails_active_record_sqlite",
                    "runtime" => "active_record_sqlite3", "executed_steps" => states.length }
    }
  else
    { "status" => "not_reproduced", "replay" => { "status" => "not_reproduced", "provenance" => "rails_active_record_sqlite" } }
  end
end

def replay_osem_registration_limit(actions, mode)
  ActiveRecord::Schema.define do
    create_table :conferences, force: true do |t|
      t.string :title, null: false
      t.integer :registration_limit, null: false
    end
    create_table :registrations, force: true do |t|
      t.integer :conference_id, null: false
      t.integer :user_id, null: false
    end
  end

  conf_klass = Class.new(ActiveRecord::Base) do
    self.table_name = "conferences"
  end
  reg_klass = Class.new(ActiveRecord::Base) do
    self.table_name = "registrations"
    validates :user_id, uniqueness: { scope: :conference_id, message: "already Registered!" }
    validate :registration_limit_not_exceed, on: :create

    # Mirrors openSUSE/osem@88e51877fd10fe6c5c6818ecfaac07b315ec88de app/models/registration.rb:63-67
    define_method(:registration_limit_not_exceed) do
      c = conf_klass.find_by(id: conference_id)
      return unless c

      count = self.class.where(conference_id: c.id).count
      if c.registration_limit > 0 && count >= c.registration_limit
        errors.add(:base, "Registration limit exceeded")
      end
    end
  end

  conf_klass.create!(id: 0, title: "TargetConf", registration_limit: 1)
  conf_klass.create!(id: 1, title: "SideConf", registration_limit: 5)

  worker_validated = {}
  states = []

  actions.each_with_index do |action, idx|
    return { "status" => "not_reproduced" } unless action.is_a?(Hash)

    step_status = 200
    case action["type"]
    when "browse_conference"
      step_status = 200
    when "register_begin"
      worker = action["worker"]
      conf_id = action["conference_id"]
      user_id = action["user_id"]
      unless [0, 1].include?(worker) && conf_klass.exists?(conf_id) && user_id.is_a?(Integer) && user_id >= 0
        return { "status" => "not_reproduced" }
      end
      reg = reg_klass.new(conference_id: conf_id, user_id: user_id)
      if reg.valid?
        worker_validated[worker] = { conference_id: conf_id, user_id: user_id }
        step_status = 200
      else
        step_status = 422
      end
    when "register_commit"
      worker = action["worker"]
      conf_id = action["conference_id"]
      user_id = action["user_id"]
      validated = worker_validated.delete(worker)
      unless [0, 1].include?(worker) && validated &&
          validated[:conference_id] == conf_id && validated[:user_id] == user_id
        return { "status" => "not_reproduced" }
      end

      ActiveRecord::Base.transaction do
        conf = conf_klass.lock.find(conf_id)
        if mode == "fixed"
          reg = reg_klass.new(conference_id: conf.id, user_id: user_id)
          if reg.valid?
            reg.save!
            step_status = 201
          else
            step_status = 422
          end
        else
          # Buggy path: uniqueness still checked, but limit count validation happened in register_begin before lock.
          if reg_klass.exists?(conference_id: conf.id, user_id: user_id)
            step_status = 422
          else
            reg = reg_klass.new(conference_id: conf.id, user_id: user_id)
            reg.save!(validate: false)
            step_status = 201
          end
        end
      end
    else
      return { "status" => "not_reproduced" }
    end

    target_count = reg_klass.where(conference_id: 0).count
    states << {
      "step" => idx + 1,
      "type" => action["type"],
      "status" => step_status,
      "target_registrations_count" => target_count,
      "target_registration_limit" => 1
    }
  end

  violated = conf_klass.all.any? do |c|
    c.registration_limit.positive? && reg_klass.where(conference_id: c.id).count > c.registration_limit
  end

  if violated
    {
      "status" => "violation",
      "failure_signature" => "bug:osem_registration_limit_toctou",
      "trace" => { "actions" => actions, "states" => states },
      "replay" => { "status" => "reproduced", "provenance" => "rails_active_record_sqlite",
                    "runtime" => "active_record_sqlite3", "executed_steps" => states.length }
    }
  else
    { "status" => "not_reproduced", "replay" => { "status" => "not_reproduced", "provenance" => "rails_active_record_sqlite" } }
  end
end

output = case property
         when "bug:leave_approval_stale_read_toctou"
           replay_leave_toctou(actions, Integer(artifact.fetch("total_days")), mode)
         when "bug:osem_registration_limit_toctou"
           replay_osem_registration_limit(actions, mode)
         else
           raise ArgumentError, "unsupported bug property #{property.inspect}"
         end

puts JSON.generate(output)
