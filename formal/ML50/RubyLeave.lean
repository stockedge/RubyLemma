import ML50.ExtendedIR

namespace ML50.ExtendedIR.RubyLeave

structure Plan where
  cap : Int
  base : Int
  divisor : Int
  discount : Int
  deriving DecidableEq

def checked : Plan := ⟨500,5,10,2⟩

structure Day where
  year : Int
  month : Int
  day : Int

def serial (d : Day) : Int :=
  let y := if d.month ≤ 2 then d.year - 1 else d.year
  let m := if d.month ≤ 2 then d.month + 9 else d.month - 3
  365*y + y/4 - y/100 + y/400 + (153*m+2)/5 + d.day

def duration (a b : Day) := serial b - serial a + 1

theorem same_day (d : Day) : duration d d = 1 := by simp [duration]
theorem leap_century :
    duration ⟨2000,2,28⟩ ⟨2000,3,1⟩ = 3 ∧ duration ⟨2100,2,28⟩ ⟨2100,3,1⟩ = 2 := by decide

def enabled (v : Val) : Bool := (isTruthy rubyProfile.truthiness v).getD false

theorem ruby_truth (v : Val) :
    enabled v = false ↔ v = .none ∨ v = .bool false := by
  cases v <;> simp [enabled, isTruthy, rubyProfile]

theorem ruby_division (n : Int) :
    evalDiv rubyProfile n 10 = .ok (.int (n.fdiv 10)) := by rfl

def fee (p : Plan) (n : Int) := p.base + n.fdiv p.divisor - (if n ≥ p.cap then p.discount else 0)

theorem policy_fee (n : Int) :
    fee checked n = 5 + n.fdiv 10 - (if n ≥ 500 then 2 else 0) := rfl

def allow (p : Plan) (manager : Bool) (n : Int) : Bool :=
  manager || decide (n ≤ p.cap)

theorem overridden (n : Int) (h : n > 500) :
    allow checked true n = true ∧ allow checked false n = false := by
  simp [allow, checked, show ¬ n ≤ 500 by omega]

def eligible (v : Val) (left days : Int) : Bool :=
  enabled v && decide (0 < days ∧ days ≤ left)

theorem balance_bound (v : Val) (left days : Int) (h : eligible v left days = true) :
    0 ≤ left - days ∧ left - days < left := by
  simp [eligible] at h
  omega

def quoteLeave (p : Plan) (manager : Bool) (v : Val) (total used : Int)
    (a b : Day) (n : Int) : List Int :=
  let left := max 0 (total-used)
  let days := duration a b
  let ok := eligible v left days
  let grant := ok && allow p manager n
  [Int.ofNat ok.toNat, Int.ofNat grant.toNat, days, if grant then left-days else left, fee p n]

def emit (p : Plan) (_ : p = checked) : String :=
  "class Employee; def approve?(v); v <= " ++ toString p.cap ++ "; end; end\n" ++
  "class Manager < Employee; def approve?(v); true; end; end\n" ++
  "module LeaveQuote\n def self.quote(policy, flag, total, used, a, b, n)\n" ++
  "  raise ArgumentError unless [Employee,Manager].include?(policy.class) && [Integer,String,TrueClass,FalseClass,NilClass].include?(flag.class)\n" ++
  "  raise ArgumentError unless policy.singleton_methods.empty? && policy.method(:approve?).owner == policy.class\n" ++
  "  raise ArgumentError unless [total,used,n].all? { |x| x.instance_of?(Integer) } && [a,b].all? { |x| x.instance_of?(Date) && x.gregorian? }\n" ++
  "  days = b.jd - a.jd + 1\n  left = [0,total-used].max\n" ++
  "  ok = flag && days.between?(1,left)\n  grant = ok && policy.approve?(n)\n" ++
  "  fee = " ++ toString p.base ++ " + n.div(" ++ toString p.divisor ++ ") - (n < " ++ toString p.cap ++ " ? 0 : " ++ toString p.discount ++ ")\n" ++
  "  [ok ? 1 : 0,grant ? 1 : 0,days,grant ? left-days : left,fee]\n end\nend\n"

end ML50.ExtendedIR.RubyLeave
