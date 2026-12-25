import Rails.LeaveApprovalRefinement
import Rails.ImportedLeaveSqlEffects
import LeanRuby.Effect.TransactionalHandler
import LeanRuby.CoreToRuby.Proofs

/-!
# General Relational SQL, Level 2 Imported Effect, and Concurrent Refinement

Proves general parametric safety and trace refinement for:
1. A multi-table relational database schema (`SqlEmployeeRow`, `SqlLeaveRequestRow`,
   `SqlAuditRow`) with primary keys, foreign keys, partial `UNIQUE (employee_id,
   request_key)` index, positive `CHECK` constraints, and per-employee balance invariants.
2. Structured SQL DML (`SqlStmt`) and strict transactional execution
   (`strictTransactionHandler relationalSqlAdapter`), proving preservation of `DbValid`
   on commit and exact snapshot restoration on rollback for arbitrary valid initial
   databases and arbitrary finite command sequences.
3. A parametric `WeakForwardSimulation` (`relationalSql_refines_multiEntitySpec`) over
   arbitrary `LeavePolicy` (with `allowNegative = false`), arbitrary multi-employee and
   multi-request states, and arbitrary actors/owners/keys.
4. Direct end-to-end refinement theorems for the Ruby/RBS-compiled Level 2 programs
   `LeaveSqlWorkflow.create_request_tx` and `LeaveSqlWorkflow.approve_request_tx`
   (`Rails/ImportedLeaveSqlEffects.lean`).
5. Concurrent interleaving execution schedules: row-lock-serialized workers preserve
   sequential refinement and `leaveUsed ≤ annualTotal` across all schedules, whereas
   unlocked stale-read checks admit a constructive TOCTOU balance-overflow trace.

Explicit formal boundary:
- Proved for the modeled relational schema, structured SQL command subset, Level 2
  `Effect.Program` interpreter, and two-worker interleaving transition systems.
- Arbitrary Ruby `eval`/metaprogramming, C extensions, and unmodeled C DBMS isolation
  engines remain outside the Lean kernel proof boundary.
-/

namespace Rails.RelationalSqlRefinement

open Examples.Authorization
open Examples.PaidLeave
open Rails.TraceRefinement
open LeanRuby.Effect
open LeanRuby.CoreToRuby

/-! ## Part 1: String / Pipe-Command Parsing Helpers -/

def digitVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

def parseNatLoop (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
      match digitVal? c with
      | some d => parseNatLoop (acc * 10 + d) cs
      | none => none

def parseNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseNatLoop 0 cs

theorem digitVal_digitChar (d : Nat) (hd : d < 10) :
    digitVal? (Nat.digitChar d) = some d := by
  have hCases :
      d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem parseNatLoop_toDigitsCore (fuel n : Nat) (ds : List Char)
    (hFuel : n < fuel) :
    parseNatLoop 0 (Nat.toDigitsCore 10 fuel n ds) = parseNatLoop n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
      rw [Nat.toDigitsCore]
      by_cases hn' : n / 10 = 0
      · simp only [hn', ↓reduceIte]
        have hlt : n < 10 := by omega
        simp [parseNatLoop, digitVal_digitChar n hlt, Nat.mod_eq_of_lt hlt]
      · simp only [hn', ↓reduceIte]
        rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega)]
        simp [parseNatLoop, digitVal_digitChar (n % 10) (by omega),
          show n / 10 * 10 + n % 10 = n by omega]

theorem toDigitsCore_all_digits (fuel n : Nat) (ds : List Char)
    (hDs : ∀ c ∈ ds, '0' ≤ c ∧ c ≤ '9') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, '0' ≤ c ∧ c ≤ '9' := by
  induction fuel generalizing n ds with
  | zero => intro c hc; exact hDs c hc
  | succ f ih =>
      rw [Nat.toDigitsCore]
      have hd : '0' ≤ Nat.digitChar (n % 10) ∧ Nat.digitChar (n % 10) ≤ '9' := by
        have hMod :
            n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
            n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
        rcases hMod with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      by_cases hn' : n / 10 = 0
      · simp only [hn', ↓reduceIte]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hd
        · exact hDs c hc'
      · simp only [hn', ↓reduceIte]
        apply ih
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hd
        · exact hDs c hc'

theorem toDigitsCore_ne_nil (fuel n : Nat) (ds : List Char) (hf : n < fuel) :
    Nat.toDigitsCore 10 fuel n ds ≠ [] := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
      rw [Nat.toDigitsCore]
      by_cases hn' : n / 10 = 0
      · simp [hn']
      · simp only [hn', ↓reduceIte]
        exact ih (n / 10) _ (by omega)

theorem parseNat_repr (n : Nat) : parseNat? (Nat.repr n) = some n := by
  unfold parseNat? Nat.repr Nat.toDigits
  have hNe := toDigitsCore_ne_nil (n + 1) n [] (by omega)
  cases hL : Nat.toDigitsCore 10 (n + 1) n [] with
  | nil => exact absurd hL hNe
  | cons c cs =>
      have hSum := parseNatLoop_toDigitsCore (n + 1) n [] (by omega)
      rw [hL] at hSum
      simpa [String.toList_ofList, parseNatLoop] using hSum

theorem intRepr_ofNat (n : Nat) : Int.repr (Int.ofNat n) = Nat.repr n := by
  simp [Int.repr]

theorem repr_no_pipe (n : Nat) : '|' ∉ (Nat.repr n).toList := by
  intro hMem
  have hDig := toDigitsCore_all_digits (n + 1) n [] (by intro c hc; cases hc) '|'
  have hMem' : '|' ∈ Nat.toDigitsCore 10 (n + 1) n [] := by
    simpa [Nat.repr, Nat.toDigits, String.toList_ofList] using hMem
  have ⟨_, hHi⟩ := hDig hMem'
  revert hHi
  decide

def splitPipeChars (acc : List Char) : List Char → List String
  | [] => [String.ofList acc.reverse]
  | c :: cs =>
      if c = '|' then String.ofList acc.reverse :: splitPipeChars [] cs
      else splitPipeChars (c :: acc) cs

def splitPipes (s : String) : List String :=
  splitPipeChars [] s.toList

theorem splitPipeChars_append_no_pipe (acc xs ys : List Char)
    (hNo : '|' ∉ xs) :
    splitPipeChars acc (xs ++ ys) = splitPipeChars (xs.reverse ++ acc) ys := by
  induction xs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      have hc : c ≠ '|' := fun h => hNo (by simp [h])
      have hcs : '|' ∉ cs := fun h => hNo (by simp [h])
      simp only [List.cons_append, splitPipeChars, hc, ↓reduceIte, ih _ hcs,
        List.reverse_cons, List.append_assoc]
      rfl

theorem splitPipes_three (a b c : String)
    (ha : '|' ∉ a.toList) (hb : '|' ∉ b.toList) (hc : '|' ∉ c.toList) :
    splitPipes (a ++ "|" ++ b ++ "|" ++ c) = [a, b, c] := by
  unfold splitPipes
  have hBar : "|".toList = ['|'] := by decide
  simp only [String.toList_append, hBar, List.append_assoc]
  rw [splitPipeChars_append_no_pipe [] a.toList _ ha]
  simp only [List.append_nil, List.nil_append, List.cons_append, splitPipeChars, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]
  rw [splitPipeChars_append_no_pipe [] b.toList _ hb]
  simp only [List.append_nil, splitPipeChars, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]
  rw [← List.append_nil c.toList, splitPipeChars_append_no_pipe [] c.toList [] hc]
  simp only [List.append_nil, splitPipeChars, List.reverse_reverse, String.ofList_toList]

theorem splitPipes_four (a b c d : String)
    (ha : '|' ∉ a.toList) (hb : '|' ∉ b.toList) (hc : '|' ∉ c.toList) (hd : '|' ∉ d.toList) :
    splitPipes (a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d) = [a, b, c, d] := by
  unfold splitPipes
  have hBar : "|".toList = ['|'] := by decide
  simp only [String.toList_append, hBar, List.append_assoc]
  rw [splitPipeChars_append_no_pipe [] a.toList _ ha]
  simp only [List.append_nil, List.nil_append, List.cons_append, splitPipeChars, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]
  rw [splitPipeChars_append_no_pipe [] b.toList _ hb]
  simp only [List.append_nil, splitPipeChars, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]
  rw [splitPipeChars_append_no_pipe [] c.toList _ hc]
  simp only [List.append_nil, splitPipeChars, ↓reduceIte,
    List.reverse_reverse, String.ofList_toList]
  rw [← List.append_nil d.toList, splitPipeChars_append_no_pipe [] d.toList [] hd]
  simp only [List.append_nil, splitPipeChars, List.reverse_reverse, String.ofList_toList]

/-! ## Part 2: Relational Database Schema & Integrity Constraints -/

structure SqlEmployeeRow where
  id : Nat
  role : Role
  tenureMonths : Nat
  annualTotal : Nat
  leaveUsed : Nat
  deriving Repr, BEq

def SqlEmployeeRow.party (r : SqlEmployeeRow) : LeaveParty :=
  ⟨r.id, r.role⟩

structure SqlLeaveRequestRow where
  id : Nat
  employeeId : Nat
  requestedDays : Nat
  requestKey : Option String
  approvedById : Option Nat
  deriving Repr, BEq, DecidableEq

structure SqlAuditRow where
  id : Nat
  eventName : String
  actorId : Nat
  employeeId : Nat
  deriving Repr, BEq, DecidableEq

structure RelationalDb where
  employees : List SqlEmployeeRow
  requests : List SqlLeaveRequestRow
  audits : List SqlAuditRow
  nextRequestId : Nat
  nextAuditId : Nat
  deriving Repr, BEq

def findEmployee? (empId : Nat) (db : RelationalDb) : Option SqlEmployeeRow :=
  db.employees.find? fun e => e.id == empId

def findRequestById? (reqId : Nat) (db : RelationalDb) : Option SqlLeaveRequestRow :=
  db.requests.find? fun r => r.id == reqId

def findRequestByKey? (empId : Nat) (key : String) (db : RelationalDb) : Option SqlLeaveRequestRow :=
  db.requests.find? fun r => r.employeeId == empId && r.requestKey == some key

structure DbValid (db : RelationalDb) : Prop where
  empPkUnique : (db.employees.map (·.id)).Nodup
  reqPkUnique : (db.requests.map (·.id)).Nodup
  auditPkUnique : (db.audits.map (·.id)).Nodup
  reqIdFresh : ∀ r ∈ db.requests, r.id < db.nextRequestId
  auditIdFresh : ∀ a ∈ db.audits, a.id < db.nextAuditId
  reqFkEmployee : ∀ r ∈ db.requests, ∃ e ∈ db.employees, e.id = r.employeeId
  reqFkApprover : ∀ r ∈ db.requests, ∀ aid, r.approvedById = some aid →
    ∃ e ∈ db.employees, e.id = aid
  auditFkActor : ∀ a ∈ db.audits, ∃ e ∈ db.employees, e.id = a.actorId
  auditFkEmployee : ∀ a ∈ db.audits, ∃ e ∈ db.employees, e.id = a.employeeId
  reqKeyUnique : ∀ r1 ∈ db.requests, ∀ r2 ∈ db.requests, ∀ k,
    r1.requestKey = some k → r2.requestKey = some k → r1.employeeId = r2.employeeId → r1.id = r2.id
  reqDaysPositive : ∀ r ∈ db.requests, 0 < r.requestedDays
  balanceInvariant : ∀ e ∈ db.employees, e.leaveUsed ≤ e.annualTotal

theorem find?_some_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      simp only [List.find?] at h
      cases hp : p y with
      | true =>
          simp [hp] at h
          rcases h with rfl
          exact ⟨by simp, hp⟩
      | false =>
          simp [hp] at h
          have ⟨hMem, hPy⟩ := ih h
          exact ⟨by simp [hMem], hPy⟩

theorem find?_eq_none_iff {α : Type} {p : α → Bool} {xs : List α} :
    xs.find? p = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.find?]
      cases hp : p y <;> simp [hp, ih]

theorem nodup_id_unique {α : Type} (getId : α → Nat) {xs : List α}
    (hNodup : (xs.map getId).Nodup) {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (hEq : getId x = getId y) :
    x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exfalso
          apply hNodup.1
          rw [hEq]
          exact List.mem_map.mpr ⟨y, hy', rfl⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exfalso
          apply hNodup.1
          rw [← hEq]
          exact List.mem_map.mpr ⟨x, hx', rfl⟩
        · exact ih hNodup.2 hx' hy'

theorem find?_map_preserves_key {α : Type} (key : α → Nat) (f : α → α) (target : Nat)
    (hKey : ∀ x, key (f x) = key x) (xs : List α) {v : α}
    (hFind : xs.find? (fun x => key x == target) = some v) :
    (xs.map f).find? (fun x => key x == target) = some (f v) := by
  induction xs with
  | nil => simp at hFind
  | cons x xs ih =>
      simp only [List.find?] at hFind
      simp only [List.map_cons, List.find?, hKey]
      cases hk : (key x == target)
      · simp [hk] at hFind
        exact ih hFind
      · simp [hk] at hFind
        subst hFind; rfl

theorem findEmployee_mem {empId : Nat} {db : RelationalDb} {e : SqlEmployeeRow}
    (h : findEmployee? empId db = some e) :
    e ∈ db.employees ∧ e.id = empId := by
  have ⟨hm, hp⟩ := find?_some_mem h
  exact ⟨hm, beq_iff_eq.mp hp⟩

theorem findRequestById_mem {reqId : Nat} {db : RelationalDb} {r : SqlLeaveRequestRow}
    (h : findRequestById? reqId db = some r) :
    r ∈ db.requests ∧ r.id = reqId := by
  have ⟨hm, hp⟩ := find?_some_mem h
  exact ⟨hm, beq_iff_eq.mp hp⟩

theorem findRequestByKey_mem {empId : Nat} {key : String} {db : RelationalDb}
    {r : SqlLeaveRequestRow} (h : findRequestByKey? empId key db = some r) :
    r ∈ db.requests ∧ r.employeeId = empId ∧ r.requestKey = some key := by
  have ⟨hm, hp⟩ := find?_some_mem h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-! ## Part 3: Structured SQL DML & Preservation of `DbValid` -/

inductive SqlStmt where
  | insertRequest (employeeId requestedDays : Nat) (requestKey : Option String)
  | consumeBalance (employeeId delta : Nat)
  | markRequestApproved (requestId approverId : Nat)
  | insertAudit (eventName : String) (actorId employeeId : Nat)
  deriving Repr, BEq, DecidableEq

def execSqlStmt (stmt : SqlStmt) (db : RelationalDb) : Except String RelationalDb :=
  match stmt with
  | .insertRequest empId days reqKey =>
      if 0 < days then
        match findEmployee? empId db with
        | none => .error "fk_violation:employee"
        | some _ =>
            let dupKey := match reqKey with
              | none => false
              | some k => (findRequestByKey? empId k db).isSome
            if dupKey then
              .error "unique_violation:request_key"
            else
              let row : SqlLeaveRequestRow := {
                id := db.nextRequestId
                employeeId := empId
                requestedDays := days
                requestKey := reqKey
                approvedById := none
              }
              .ok {
                db with
                requests := db.requests ++ [row]
                nextRequestId := db.nextRequestId + 1
              }
      else
        .error "check_violation:requested_days"
  | .consumeBalance empId delta =>
      match findEmployee? empId db with
      | none => .error "not_found:employee"
      | some emp =>
          if emp.leaveUsed + delta ≤ emp.annualTotal then
            .ok {
              db with
              employees := db.employees.map fun e =>
                if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e
            }
          else
            .error "check_violation:balance_exceeded"
  | .markRequestApproved reqId actorId =>
      match findEmployee? actorId db with
      | none => .error "fk_violation:approver"
      | some _ =>
          match findRequestById? reqId db with
          | none => .error "not_found:request"
          | some req =>
              match req.approvedById with
              | some _ => .error "already_approved"
              | none =>
                  .ok {
                    db with
                    requests := db.requests.map fun r =>
                      if r.id == reqId then { r with approvedById := some actorId } else r
                  }
  | .insertAudit eventName actorId empId =>
      match findEmployee? actorId db, findEmployee? empId db with
      | some _, some _ =>
          let row : SqlAuditRow := {
            id := db.nextAuditId
            eventName := eventName
            actorId := actorId
            employeeId := empId
          }
          .ok {
            db with
            audits := db.audits ++ [row]
            nextAuditId := db.nextAuditId + 1
          }
      | _, _ => .error "fk_violation:audit"

theorem execSqlStmt_preserves_dbValid (stmt : SqlStmt) (db db' : RelationalDb)
    (hValid : DbValid db) (hExec : execSqlStmt stmt db = .ok db') :
    DbValid db' := by
  cases stmt with
  | insertRequest empId days reqKey =>
      simp only [execSqlStmt] at hExec
      by_cases hDays : 0 < days
      · simp only [hDays, ↓reduceIte] at hExec
        cases hEmp : findEmployee? empId db with
        | none => simp [hEmp] at hExec
        | some emp =>
            simp only [hEmp] at hExec
            have hEmpMem := findEmployee_mem hEmp
            have hNoDupKey : ∀ k, reqKey = some k → findRequestByKey? empId k db = none := by
              intro k hk
              subst hk
              cases hK : findRequestByKey? empId k db with
              | none => rfl
              | some _ => simp [hK] at hExec
            have hDbEq :
                db' = {
                  db with
                  requests := db.requests ++ [⟨db.nextRequestId, empId, days, reqKey, none⟩]
                  nextRequestId := db.nextRequestId + 1
                } := by
              cases reqKey with
              | none =>
                  simp only at hExec
                  cases hExec; rfl
              | some k =>
                  have hK := hNoDupKey k rfl
                  simp only [hK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hExec
                  cases hExec; rfl
            rw [hDbEq]
            refine {
              empPkUnique := hValid.empPkUnique
              reqPkUnique := ?_
              auditPkUnique := hValid.auditPkUnique
              reqIdFresh := ?_
              auditIdFresh := hValid.auditIdFresh
              reqFkEmployee := ?_
              reqFkApprover := ?_
              auditFkActor := hValid.auditFkActor
              auditFkEmployee := hValid.auditFkEmployee
              reqKeyUnique := ?_
              reqDaysPositive := ?_
              balanceInvariant := hValid.balanceInvariant
            }
            · rw [List.map_append, List.map_singleton]
              refine List.nodup_append.mpr ⟨hValid.reqPkUnique, by simp, ?_⟩
              intro x hx y hy hEq
              simp only [List.mem_singleton] at hy
              subst hy
              rcases List.mem_map.mp hx with ⟨r0, hr0, rfl⟩
              have hLt := hValid.reqIdFresh r0 hr0
              omega
            · intro r hr
              rcases List.mem_append.mp hr with hrOld | hrNew
              · have := hValid.reqIdFresh r hrOld
                dsimp only; omega
              · simp only [List.mem_singleton] at hrNew
                subst hrNew; dsimp only; omega
            · intro r hr
              rcases List.mem_append.mp hr with hrOld | hrNew
              · exact hValid.reqFkEmployee r hrOld
              · simp only [List.mem_singleton] at hrNew
                subst hrNew
                exact ⟨emp, hEmpMem.1, hEmpMem.2⟩
            · intro r hr aid hAid
              rcases List.mem_append.mp hr with hrOld | hrNew
              · exact hValid.reqFkApprover r hrOld aid hAid
              · simp only [List.mem_singleton] at hrNew
                subst hrNew
                simp at hAid
            · intro r1 hr1 r2 hr2 k hk1 hk2 hEmpEq
              rcases List.mem_append.mp hr1 with h1 | h1 <;>
              rcases List.mem_append.mp hr2 with h2 | h2
              · exact hValid.reqKeyUnique r1 h1 r2 h2 k hk1 hk2 hEmpEq
              · simp only [List.mem_singleton] at h2
                subst h2
                dsimp only at hEmpEq hk2
                have hKeyFind := hNoDupKey k hk2
                exfalso
                have hAll := (find?_eq_none_iff).mp hKeyFind r1 h1
                simp [hEmpEq, hk1] at hAll
              · simp only [List.mem_singleton] at h1
                subst h1
                dsimp only at hEmpEq hk1
                have hKeyFind := hNoDupKey k hk1
                exfalso
                have hAll := (find?_eq_none_iff).mp hKeyFind r2 h2
                simp [← hEmpEq, hk2] at hAll
              · simp only [List.mem_singleton] at h1 h2
                subst h1; subst h2; rfl
            · intro r hr
              rcases List.mem_append.mp hr with hrOld | hrNew
              · exact hValid.reqDaysPositive r hrOld
              · simp only [List.mem_singleton] at hrNew
                subst hrNew
                exact hDays
      · simp [hDays] at hExec
  | consumeBalance empId delta =>
      simp only [execSqlStmt] at hExec
      cases hEmp : findEmployee? empId db with
      | none => simp [hEmp] at hExec
      | some emp =>
          simp only [hEmp] at hExec
          have hEmpMem := findEmployee_mem hEmp
          by_cases hFits : emp.leaveUsed + delta ≤ emp.annualTotal
          · simp only [hFits, ↓reduceIte] at hExec
            cases hExec
            have hMapId :
                (db.employees.map (fun e =>
                  if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e)).map (·.id) =
                  db.employees.map (·.id) := by
              rw [List.map_map]
              congr 1
              funext e
              by_cases hid : e.id = empId <;> simp [hid]
            refine {
              empPkUnique := by rw [hMapId]; exact hValid.empPkUnique
              reqPkUnique := hValid.reqPkUnique
              auditPkUnique := hValid.auditPkUnique
              reqIdFresh := hValid.reqIdFresh
              auditIdFresh := hValid.auditIdFresh
              reqFkEmployee := ?_
              reqFkApprover := ?_
              auditFkActor := ?_
              auditFkEmployee := ?_
              reqKeyUnique := hValid.reqKeyUnique
              reqDaysPositive := hValid.reqDaysPositive
              balanceInvariant := ?_
            }
            · intro r hr
              rcases hValid.reqFkEmployee r hr with ⟨e, he, hid⟩
              refine ⟨if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e,
                List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
              cases hBeq : (e.id == empId) <;> simp [hid]
            · intro r hr aid hAid
              rcases hValid.reqFkApprover r hr aid hAid with ⟨e, he, hid⟩
              refine ⟨if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e,
                List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
              cases hBeq : (e.id == empId) <;> simp [hid]
            · intro a ha
              rcases hValid.auditFkActor a ha with ⟨e, he, hid⟩
              refine ⟨if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e,
                List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
              cases hBeq : (e.id == empId) <;> simp [hid]
            · intro a ha
              rcases hValid.auditFkEmployee a ha with ⟨e, he, hid⟩
              refine ⟨if e.id == empId then { e with leaveUsed := e.leaveUsed + delta } else e,
                List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
              cases hBeq : (e.id == empId) <;> simp [hid]
            · intro e he
              rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
              by_cases hid : e0.id = empId
              · have hSame : e0 = emp :=
                  nodup_id_unique (·.id) hValid.empPkUnique he0 hEmpMem.1 (hid.trans hEmpMem.2.symm)
                subst hSame
                simp [hid, hFits]
              · have hBeq : (e0.id == empId) = false := beq_false_of_ne hid
                simp [hBeq, hValid.balanceInvariant e0 he0]
          · simp [hFits] at hExec
  | markRequestApproved reqId actorId =>
      simp only [execSqlStmt] at hExec
      cases hAct : findEmployee? actorId db with
      | none => simp [hAct] at hExec
      | some actor =>
          have hActMem := findEmployee_mem hAct
          simp only [hAct] at hExec
          cases hReq : findRequestById? reqId db with
          | none => simp [hReq] at hExec
          | some req =>
              simp only [hReq] at hExec
              cases hApp : req.approvedById with
              | some _ => simp [hApp] at hExec
              | none =>
                  simp only [hApp] at hExec
                  cases hExec
                  have hMapId :
                      (db.requests.map (fun r =>
                        if r.id == reqId then { r with approvedById := some actorId } else r)).map (·.id) =
                        db.requests.map (·.id) := by
                    rw [List.map_map]
                    congr 1
                    funext r
                    by_cases hid : r.id = reqId <;> simp [hid]
                  refine {
                    empPkUnique := hValid.empPkUnique
                    reqPkUnique := by rw [hMapId]; exact hValid.reqPkUnique
                    auditPkUnique := hValid.auditPkUnique
                    reqIdFresh := ?_
                    auditIdFresh := hValid.auditIdFresh
                    reqFkEmployee := ?_
                    reqFkApprover := ?_
                    auditFkActor := hValid.auditFkActor
                    auditFkEmployee := hValid.auditFkEmployee
                    reqKeyUnique := ?_
                    reqDaysPositive := ?_
                    balanceInvariant := hValid.balanceInvariant
                  }
                  · intro r hr
                    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
                    cases hid : (r0.id == reqId) <;> simp [hValid.reqIdFresh r0 hr0]
                  · intro r hr
                    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
                    cases hid : (r0.id == reqId) <;> simp <;> exact hValid.reqFkEmployee r0 hr0
                  · intro r hr aid hAid
                    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
                    cases hid : (r0.id == reqId)
                    · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hAid
                      exact hValid.reqFkApprover r0 hr0 aid hAid
                    · simp only [hid, ↓reduceIte] at hAid
                      cases hAid
                      exact ⟨actor, hActMem.1, hActMem.2⟩
                  · intro r1 hr1 r2 hr2 k hk1 hk2 hEmpEq
                    rcases List.mem_map.mp hr1 with ⟨x1, hx1, rfl⟩
                    rcases List.mem_map.mp hr2 with ⟨x2, hx2, rfl⟩
                    have hK1 : x1.requestKey = some k := by
                      cases h1 : (x1.id == reqId) <;> simpa [h1] using hk1
                    have hK2 : x2.requestKey = some k := by
                      cases h2 : (x2.id == reqId) <;> simpa [h2] using hk2
                    have hE : x1.employeeId = x2.employeeId := by
                      cases h1 : (x1.id == reqId) <;> cases h2 : (x2.id == reqId) <;>
                        simpa [h1, h2] using hEmpEq
                    have hIdEq := hValid.reqKeyUnique x1 hx1 x2 hx2 k hK1 hK2 hE
                    cases h1 : (x1.id == reqId) <;> cases h2 : (x2.id == reqId) <;>
                      simp [hIdEq]
                  · intro r hr
                    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
                    cases hid : (r0.id == reqId) <;> simp [hValid.reqDaysPositive r0 hr0]
  | insertAudit eventName actorId empId =>
      simp only [execSqlStmt] at hExec
      cases hAct : findEmployee? actorId db with
      | none => simp [hAct] at hExec
      | some actor =>
          cases hEmp : findEmployee? empId db with
          | none => simp [hAct, hEmp] at hExec
          | some emp =>
              have hActMem := findEmployee_mem hAct
              have hEmpMem := findEmployee_mem hEmp
              simp only [hAct, hEmp] at hExec
              cases hExec
              refine {
                empPkUnique := hValid.empPkUnique
                reqPkUnique := hValid.reqPkUnique
                auditPkUnique := ?_
                reqIdFresh := hValid.reqIdFresh
                auditIdFresh := ?_
                reqFkEmployee := hValid.reqFkEmployee
                reqFkApprover := hValid.reqFkApprover
                auditFkActor := ?_
                auditFkEmployee := ?_
                reqKeyUnique := hValid.reqKeyUnique
                reqDaysPositive := hValid.reqDaysPositive
                balanceInvariant := hValid.balanceInvariant
              }
              · rw [List.map_append, List.map_singleton]
                refine List.nodup_append.mpr ⟨hValid.auditPkUnique, by simp, ?_⟩
                intro x hx y hy hEq
                simp only [List.mem_singleton] at hy
                subst hy
                rcases List.mem_map.mp hx with ⟨a0, ha0, rfl⟩
                have hLt := hValid.auditIdFresh a0 ha0
                omega
              · intro a ha
                rcases List.mem_append.mp ha with haOld | haNew
                · have := hValid.auditIdFresh a haOld
                  dsimp only; omega
                · simp only [List.mem_singleton] at haNew
                  subst haNew; dsimp only; omega
              · intro a ha
                rcases List.mem_append.mp ha with haOld | haNew
                · exact hValid.auditFkActor a haOld
                · simp only [List.mem_singleton] at haNew
                  subst haNew
                  exact ⟨actor, hActMem.1, hActMem.2⟩
              · intro a ha
                rcases List.mem_append.mp ha with haOld | haNew
                · exact hValid.auditFkEmployee a haOld
                · simp only [List.mem_singleton] at haNew
                  subst haNew
                  exact ⟨emp, hEmpMem.1, hEmpMem.2⟩

def readSqlQuery (query : String) (db : RelationalDb) : Option String :=
  match splitPipes query with
  | ["REQ_BY_KEY", empIdStr, key] =>
      match parseNat? empIdStr with
      | some empId => (findRequestByKey? empId key db).map (fun r => Nat.repr r.id)
      | none => none
  | ["EMP_USED", empIdStr] =>
      match parseNat? empIdStr with
      | some empId => (findEmployee? empId db).map (fun e => Nat.repr e.leaveUsed)
      | none => none
  | ["REQ_APPROVED", reqIdStr] =>
      match parseNat? reqIdStr with
      | some reqId =>
          match findRequestById? reqId db with
          | some r => r.approvedById.map Nat.repr
          | none => none
      | none => none
  | _ => none

def parseSqlCommand? (cmd : String) : Option SqlStmt :=
  match splitPipes cmd with
  | ["INSERT_REQ", empIdStr, daysStr, key] =>
      match parseNat? empIdStr, parseNat? daysStr with
      | some empId, some days => some (.insertRequest empId days (some key))
      | _, _ => none
  | ["CONSUME_BALANCE", empIdStr, daysStr] =>
      match parseNat? empIdStr, parseNat? daysStr with
      | some empId, some days => some (.consumeBalance empId days)
      | _, _ => none
  | ["MARK_APPROVED", reqIdStr, actorIdStr] =>
      match parseNat? reqIdStr, parseNat? actorIdStr with
      | some reqId, some actorId => some (.markRequestApproved reqId actorId)
      | _, _ => none
  | ["INSERT_AUDIT", eventName, actorIdStr, empIdStr] =>
      match parseNat? actorIdStr, parseNat? empIdStr with
      | some actorId, some empId => some (.insertAudit eventName actorId empId)
      | _, _ => none
  | _ => none

def relationalSqlAdapter : TransactionalAdapter RelationalDb where
  read := readSqlQuery
  exec := fun cmd db =>
    match parseSqlCommand? cmd with
    | some stmt => execSqlStmt stmt db
    | none => .error s!"unrecognized SQL command: {cmd}"

def txStateDbValid : TransactionState RelationalDb → Prop
  | .outside db => DbValid db
  | .inside snapshot working => DbValid snapshot ∧ DbValid working

def outcomeDbValid {α : Type} : Outcome α (TransactionState RelationalDb) → Prop
  | .returned _ finalState => txStateDbValid finalState.store
  | .raised _ finalState => txStateDbValid finalState.store
  | .outOfFuel finalState => txStateDbValid finalState.store

theorem strictSqlTransaction_preserves_outcomeDbValid :
    ∀ {α : Type} (fuel : Nat) (prog : Program α)
      (state : LeanRuby.Effect.State (TransactionState RelationalDb)),
      txStateDbValid state.store →
      outcomeDbValid (run (strictTransactionHandler relationalSqlAdapter) fuel prog state) := by
  intro α fuel
  induction fuel with
  | zero =>
      intro prog state hValid
      cases prog <;> simp [run, outcomeDbValid, hValid]
  | succ fuel ih =>
      intro prog state hValid
      cases prog with
      | pure v => simp [run, outcomeDbValid, hValid]
      | raise msg => simp [run, outcomeDbValid, hValid]
      | coreCall program coreFuel fn args nextStep =>
          simp only [run]
          cases evalCore program coreFuel [] (.call fn args) with
          | error msg => simp [outcomeDbValid, hValid]
          | ok val => exact ih (nextStep val) state hValid
      | perform request nextStep =>
          simp only [run]
          cases hH : strictTransactionHandler relationalSqlAdapter request state.store with
          | failure msg st' =>
              have hKeep : txStateDbValid st' := by
                cases request <;> cases hStore : state.store <;>
                  simp only [hStore, strictTransactionHandler] at hValid hH
                all_goals
                  first
                  | (cases hH; exact hValid)
                  | (split at hH <;> cases hH <;> exact hValid)
                  | exact absurd hH (by simp)
              simpa [outcomeDbValid] using hKeep
          | success resp st' =>
              have hStepValid : txStateDbValid st' := by
                cases request with
                | databaseRead _ =>
                    simp [strictTransactionHandler] at hH
                    rcases hH with ⟨_, rfl⟩
                    exact hValid
                | databaseExecute cmd =>
                    cases hStore : state.store with
                    | outside c => simp [strictTransactionHandler, hStore] at hH
                    | inside snap work =>
                        simp only [strictTransactionHandler, hStore] at hH
                        cases hExec : relationalSqlAdapter.exec cmd work with
                        | error _ => simp [hExec] at hH
                        | ok nextWork =>
                            simp only [hExec] at hH
                            cases hH
                            rw [hStore] at hValid
                            simp only [txStateDbValid] at hValid ⊢
                            refine ⟨hValid.1, ?_⟩
                            simp only [relationalSqlAdapter] at hExec
                            cases hParse : parseSqlCommand? cmd with
                            | none => simp [hParse] at hExec
                            | some stmt =>
                                simp only [hParse] at hExec
                                exact execSqlStmt_preserves_dbValid stmt work nextWork hValid.2 hExec
                | beginTransaction =>
                    cases hStore : state.store with
                    | outside c =>
                        simp [strictTransactionHandler, hStore] at hH
                        cases hH
                        rw [hStore] at hValid
                        exact ⟨hValid, hValid⟩
                    | inside _ _ => simp [strictTransactionHandler, hStore] at hH
                | commitTransaction =>
                    cases hStore : state.store with
                    | outside _ => simp [strictTransactionHandler, hStore] at hH
                    | inside _ work =>
                        simp [strictTransactionHandler, hStore] at hH
                        cases hH
                        rw [hStore] at hValid
                        exact hValid.2
                | rollbackTransaction =>
                    cases hStore : state.store with
                    | outside _ => simp [strictTransactionHandler, hStore] at hH
                    | inside snap _ =>
                        simp [strictTransactionHandler, hStore] at hH
                        cases hH
                        rw [hStore] at hValid
                        exact hValid.1
                | httpGet _ | readClock | enqueueJob _ =>
                    simp [strictTransactionHandler] at hH
              exact ih (nextStep resp)
                { store := st', trace := state.trace ++ [Request.event request] } hStepValid

theorem strictSqlTransaction_preserves_dbValid {α : Type}
    (fuel : Nat) (prog : Program α) (db0 : RelationalDb)
    (hValid : DbValid db0) :
    (∀ ret db' tr,
      run (strictTransactionHandler relationalSqlAdapter) fuel prog ⟨.outside db0, []⟩ =
        .returned ret ⟨.outside db', tr⟩ →
      DbValid db' ∧ transactionSafe false tr = true) ∧
    (∀ msg db' tr,
      run (strictTransactionHandler relationalSqlAdapter) fuel prog ⟨.outside db0, []⟩ =
        .raised msg ⟨.outside db', tr⟩ →
      DbValid db') := by
  have hGen := strictSqlTransaction_preserves_outcomeDbValid fuel prog ⟨.outside db0, []⟩ hValid
  constructor
  · intro ret db' tr hRun
    rw [hRun] at hGen
    exact ⟨hGen, run_strictTransactionHandler_returned_safe relationalSqlAdapter fuel prog db0 ret db' tr hRun⟩
  · intro msg db' tr hRun
    rw [hRun] at hGen
    exact hGen

/-! ## Part 4: Parametric Multi-Entity & Multi-Policy `WeakForwardSimulation` -/

theorem evaluateLeaveRequest_approved_iff
    (total used requested tenureMonths : Nat) (policy : LeavePolicy)
    (hNoNeg : policy.allowNegative = false) (hWithin : used ≤ total) :
    (∃ rem, evaluateLeaveRequest total used requested tenureMonths policy = .approved rem) ↔
      (policy.minTenureMonths ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total) := by
  unfold evaluateLeaveRequest
  by_cases hTenure : tenureMonths < policy.minTenureMonths
  · simp [hTenure]; omega
  · simp only [hTenure, ↓reduceIte]
    by_cases hZero : requested == 0
    · have hEq : requested = 0 := beq_iff_eq.mp hZero
      simp [hEq]
    · have hNe : requested ≠ 0 := fun h => hZero (beq_iff_eq.mpr h)
      have hPos : 0 < requested := Nat.pos_of_ne_zero hNe
      simp only [hZero, Bool.false_eq_true, ↓reduceIte]
      have hAvail : remainingLeave total used = total - used := rfl
      by_cases hFits : requested ≤ total - used
      · have hSum : used + requested ≤ total := by omega
        simp [hAvail, hFits, hSum, hPos]; omega
      · have hNotSum : ¬ (used + requested ≤ total) := by omega
        simp [hAvail, hFits, hNoNeg, hNotSum]

def encodeSqlStmt : SqlStmt → String
  | .insertRequest empId days (some k) =>
      "INSERT_REQ|" ++ Nat.repr empId ++ "|" ++ Nat.repr days ++ "|" ++ k
  | .insertRequest empId days none =>
      "INSERT_REQ|" ++ Nat.repr empId ++ "|" ++ Nat.repr days ++ "|"
  | .consumeBalance empId days =>
      "CONSUME_BALANCE|" ++ Nat.repr empId ++ "|" ++ Nat.repr days
  | .markRequestApproved reqId actorId =>
      "MARK_APPROVED|" ++ Nat.repr reqId ++ "|" ++ Nat.repr actorId
  | .insertAudit eventName actorId empId =>
      "INSERT_AUDIT|" ++ eventName ++ "|" ++ Nat.repr actorId ++ "|" ++ Nat.repr empId

theorem parseSqlCommand_insertRequest (empId days : Nat) (key : String)
    (hKey : '|' ∉ key.toList) :
    parseSqlCommand? ("INSERT_REQ|" ++ Nat.repr empId ++ "|" ++ Nat.repr days ++ "|" ++ key) =
      some (.insertRequest empId days (some key)) := by
  unfold parseSqlCommand?
  have hStr :
      "INSERT_REQ|" ++ Nat.repr empId ++ "|" ++ Nat.repr days ++ "|" ++ key =
        "INSERT_REQ" ++ "|" ++ Nat.repr empId ++ "|" ++ Nat.repr days ++ "|" ++ key := rfl
  have h1 : '|' ∉ "INSERT_REQ".toList := by decide
  rw [hStr, splitPipes_four "INSERT_REQ" (Nat.repr empId) (Nat.repr days) key h1
    (repr_no_pipe empId) (repr_no_pipe days) hKey]
  simp [parseNat_repr]

theorem parseSqlCommand_consumeBalance (empId days : Nat) :
    parseSqlCommand? ("CONSUME_BALANCE|" ++ Nat.repr empId ++ "|" ++ Nat.repr days) =
      some (.consumeBalance empId days) := by
  unfold parseSqlCommand?
  have hStr :
      "CONSUME_BALANCE|" ++ Nat.repr empId ++ "|" ++ Nat.repr days =
        "CONSUME_BALANCE" ++ "|" ++ Nat.repr empId ++ "|" ++ Nat.repr days := rfl
  have h1 : '|' ∉ "CONSUME_BALANCE".toList := by decide
  rw [hStr, splitPipes_three "CONSUME_BALANCE" (Nat.repr empId) (Nat.repr days) h1
    (repr_no_pipe empId) (repr_no_pipe days)]
  simp [parseNat_repr]

theorem parseSqlCommand_markApproved (reqId actorId : Nat) :
    parseSqlCommand? ("MARK_APPROVED|" ++ Nat.repr reqId ++ "|" ++ Nat.repr actorId) =
      some (.markRequestApproved reqId actorId) := by
  unfold parseSqlCommand?
  have hStr :
      "MARK_APPROVED|" ++ Nat.repr reqId ++ "|" ++ Nat.repr actorId =
        "MARK_APPROVED" ++ "|" ++ Nat.repr reqId ++ "|" ++ Nat.repr actorId := rfl
  have h1 : '|' ∉ "MARK_APPROVED".toList := by decide
  rw [hStr, splitPipes_three "MARK_APPROVED" (Nat.repr reqId) (Nat.repr actorId) h1
    (repr_no_pipe reqId) (repr_no_pipe actorId)]
  simp [parseNat_repr]

theorem parseSqlCommand_insertAudit (eventName : String) (actorId empId : Nat)
    (hName : '|' ∉ eventName.toList) :
    parseSqlCommand? ("INSERT_AUDIT|" ++ eventName ++ "|" ++ Nat.repr actorId ++ "|" ++ Nat.repr empId) =
      some (.insertAudit eventName actorId empId) := by
  unfold parseSqlCommand?
  have hStr :
      "INSERT_AUDIT|" ++ eventName ++ "|" ++ Nat.repr actorId ++ "|" ++ Nat.repr empId =
        "INSERT_AUDIT" ++ "|" ++ eventName ++ "|" ++ Nat.repr actorId ++ "|" ++ Nat.repr empId := rfl
  have h1 : '|' ∉ "INSERT_AUDIT".toList := by decide
  rw [hStr, splitPipes_four "INSERT_AUDIT" eventName (Nat.repr actorId) (Nat.repr empId) h1
    hName (repr_no_pipe actorId) (repr_no_pipe empId)]
  simp [parseNat_repr]

theorem readSqlQuery_reqByKey (empId : Nat) (key : String) (db : RelationalDb)
    (hKey : '|' ∉ key.toList) :
    readSqlQuery ("REQ_BY_KEY|" ++ Nat.repr empId ++ "|" ++ key) db =
      (findRequestByKey? empId key db).map (fun r => Nat.repr r.id) := by
  unfold readSqlQuery
  have hStr :
      "REQ_BY_KEY|" ++ Nat.repr empId ++ "|" ++ key =
        "REQ_BY_KEY" ++ "|" ++ Nat.repr empId ++ "|" ++ key := rfl
  have h1 : '|' ∉ "REQ_BY_KEY".toList := by decide
  rw [hStr, splitPipes_three "REQ_BY_KEY" (Nat.repr empId) key h1 (repr_no_pipe empId) hKey]
  simp [parseNat_repr]

/-- Domain-level SQL transaction actions executed over arbitrary `LeavePolicy`,
    arbitrary multi-employee `RelationalDb`, and arbitrary request keys/actors. -/
def runSqlCreateTx (policy : LeavePolicy) (actorId ownerId days : Nat) (key : String)
    (db : RelationalDb) : RelationalDb × Nat :=
  match findEmployee? actorId db, findEmployee? ownerId db with
  | some actor, some owner =>
      if !authorizeLeave actor.party .request owner.party then
        (db, 403)
      else
        match findRequestByKey? ownerId key db with
        | some _ => (db, 200)
        | none =>
            match evaluateLeaveRequest owner.annualTotal owner.leaveUsed days owner.tenureMonths policy with
            | .rejected _ => (db, 422)
            | .approved _ =>
                match applyStatements relationalSqlAdapter.exec
                    [encodeSqlStmt (.insertRequest ownerId days (some key)),
                     encodeSqlStmt (.insertAudit "leave_requested" actorId ownerId)] db with
                | .ok db' => (db', 201)
                | .error _ => (db, 500)
  | _, _ => (db, 404)

def runSqlApproveTx (policy : LeavePolicy) (actorId reqId : Nat)
    (db : RelationalDb) : RelationalDb × Nat :=
  match findEmployee? actorId db, findRequestById? reqId db with
  | some actor, some req =>
      match findEmployee? req.employeeId db with
      | none => (db, 404)
      | some owner =>
          if !authorizeLeave actor.party .approve owner.party then
            (db, 403)
          else
            match req.approvedById with
            | some _ => (db, 200)
            | none =>
                match evaluateLeaveRequest owner.annualTotal owner.leaveUsed req.requestedDays
                    owner.tenureMonths policy with
                | .rejected _ => (db, 422)
                | .approved _ =>
                    match applyStatements relationalSqlAdapter.exec
                        [encodeSqlStmt (.consumeBalance owner.id req.requestedDays),
                         encodeSqlStmt (.markRequestApproved req.id actorId),
                         encodeSqlStmt (.insertAudit "leave_approved" actorId owner.id)] db with
                    | .ok db' => (db', 200)
                    | .error _ => (db, 500)
  | _, _ => (db, 404)

theorem applyStatements_sql_preserves_dbValid (stmts : List String) (db db' : RelationalDb)
    (hValid : DbValid db)
    (hApply : applyStatements relationalSqlAdapter.exec stmts db = .ok db') :
    DbValid db' := by
  induction stmts generalizing db with
  | nil =>
      simp only [applyStatements] at hApply
      cases hApply
      exact hValid
  | cons stmt rest ih =>
      simp only [applyStatements, bind, Except.bind] at hApply
      cases hStep : relationalSqlAdapter.exec stmt db with
      | error _ => simp [hStep] at hApply
      | ok mid =>
          simp only [hStep] at hApply
          simp only [relationalSqlAdapter] at hStep
          cases hParse : parseSqlCommand? stmt with
          | none => simp [hParse] at hStep
          | some sql =>
              simp only [hParse] at hStep
              exact ih mid (execSqlStmt_preserves_dbValid sql db mid hValid hStep) hApply

theorem runSqlCreateTx_preserves_dbValid (policy : LeavePolicy) (actorId ownerId days : Nat)
    (key : String) (db : RelationalDb) (hValid : DbValid db) :
    DbValid (runSqlCreateTx policy actorId ownerId days key db).1 := by
  unfold runSqlCreateTx
  cases hA : findEmployee? actorId db <;> cases hO : findEmployee? ownerId db
  · exact hValid
  · exact hValid
  · exact hValid
  · next actor owner =>
    simp only
    by_cases hAuth : authorizeLeave actor.party .request owner.party
    · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hK : findRequestByKey? ownerId key db with
      | some _ => exact hValid
      | none =>
          cases evaluateLeaveRequest owner.annualTotal owner.leaveUsed days owner.tenureMonths policy with
          | rejected _ => exact hValid
          | approved _ =>
              cases hAp : applyStatements relationalSqlAdapter.exec _ db with
              | error _ => exact hValid
              | ok db' => exact applyStatements_sql_preserves_dbValid _ db db' hValid hAp
    · simp [hAuth, hValid]

theorem runSqlApproveTx_preserves_dbValid (policy : LeavePolicy) (actorId reqId : Nat)
    (db : RelationalDb) (hValid : DbValid db) :
    DbValid (runSqlApproveTx policy actorId reqId db).1 := by
  unfold runSqlApproveTx
  cases hA : findEmployee? actorId db <;> cases hR : findRequestById? reqId db
  · exact hValid
  · exact hValid
  · exact hValid
  · next actor req =>
    simp only
    cases hO : findEmployee? req.employeeId db with
    | none => exact hValid
    | some owner =>
        by_cases hAuth : authorizeLeave actor.party .approve owner.party
        · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases req.approvedById with
          | some _ => exact hValid
          | none =>
              cases evaluateLeaveRequest owner.annualTotal owner.leaveUsed req.requestedDays owner.tenureMonths policy with
              | rejected _ => exact hValid
              | approved _ =>
                  cases hAp : applyStatements relationalSqlAdapter.exec _ db with
                  | error _ => exact hValid
                  | ok db' => exact applyStatements_sql_preserves_dbValid _ db db' hValid hAp
        · simp [hAuth, hValid]

inductive RelationalAction where
  | create (actorId ownerId requestDays : Nat) (reqKey : String)
      (status usedAfter : Nat)
  | approve (actorId requestId status usedAfter : Nat)
  deriving Repr, BEq

structure SpecEmployeeRow where
  id : Nat
  role : Role
  tenureMonths : Nat
  annualTotal : Nat
  leaveUsed : Nat
  deriving Repr, BEq

structure SpecRequestRow where
  id : Nat
  employeeId : Nat
  requestedDays : Nat
  requestKey : Option String
  approvedById : Option Nat
  deriving Repr, BEq, DecidableEq

structure MultiEntitySpecState where
  employees : List SpecEmployeeRow
  requests : List SpecRequestRow
  nextRequestId : Nat
  deriving Repr, BEq

def projectEmp (e : SqlEmployeeRow) : SpecEmployeeRow :=
  ⟨e.id, e.role, e.tenureMonths, e.annualTotal, e.leaveUsed⟩

def projectReq (r : SqlLeaveRequestRow) : SpecRequestRow :=
  ⟨r.id, r.employeeId, r.requestedDays, r.requestKey, r.approvedById⟩

def projectSpec (db : RelationalDb) : MultiEntitySpecState :=
  ⟨db.employees.map projectEmp, db.requests.map projectReq, db.nextRequestId⟩

def findSpecEmployee? (empId : Nat) (s : MultiEntitySpecState) : Option SpecEmployeeRow :=
  s.employees.find? fun e => e.id == empId

def findSpecRequestById? (reqId : Nat) (s : MultiEntitySpecState) : Option SpecRequestRow :=
  s.requests.find? fun r => r.id == reqId

def findSpecRequestByKey? (empId : Nat) (key : String) (s : MultiEntitySpecState) :
    Option SpecRequestRow :=
  s.requests.find? fun r => r.employeeId == empId && r.requestKey == some key

theorem specFindEmployee_project (empId : Nat) (db : RelationalDb) :
    findSpecEmployee? empId (projectSpec db) = (findEmployee? empId db).map projectEmp := by
  unfold findSpecEmployee? findEmployee? projectSpec
  induction db.employees with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, List.find?]
      cases hid : (e.id == empId) <;> simp [projectEmp, hid, ih]

theorem specFindRequestById_project (reqId : Nat) (db : RelationalDb) :
    findSpecRequestById? reqId (projectSpec db) = (findRequestById? reqId db).map projectReq := by
  unfold findSpecRequestById? findRequestById? projectSpec
  induction db.requests with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.find?]
      cases hid : (r.id == reqId) <;> simp [projectReq, hid, ih]

theorem specFindRequestByKey_project (empId : Nat) (key : String) (db : RelationalDb) :
    findSpecRequestByKey? empId key (projectSpec db) =
      (findRequestByKey? empId key db).map projectReq := by
  unfold findSpecRequestByKey? findRequestByKey? projectSpec
  induction db.requests with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.find?]
      cases hCond : (r.employeeId == empId && r.requestKey == some key) <;>
        simp [projectReq, hCond, ih]

def specCreateStep (policy : LeavePolicy) (actorId ownerId days : Nat) (key : String)
    (s : MultiEntitySpecState) : MultiEntitySpecState × Nat :=
  match findSpecEmployee? actorId s, findSpecEmployee? ownerId s with
  | some actor, some owner =>
      if !authorizeLeave ⟨actor.id, actor.role⟩ .request ⟨owner.id, owner.role⟩ then
        (s, 403)
      else
        match findSpecRequestByKey? ownerId key s with
        | some _ => (s, 200)
        | none =>
            match evaluateLeaveRequest owner.annualTotal owner.leaveUsed days owner.tenureMonths policy with
            | .rejected _ => (s, 422)
            | .approved _ =>
                if 0 < days then
                  let row : SpecRequestRow := ⟨s.nextRequestId, ownerId, days, some key, none⟩
                  ({ s with requests := s.requests ++ [row], nextRequestId := s.nextRequestId + 1 }, 201)
                else (s, 422)
  | _, _ => (s, 404)

def specApproveStep (policy : LeavePolicy) (actorId reqId : Nat)
    (s : MultiEntitySpecState) : MultiEntitySpecState × Nat :=
  match findSpecEmployee? actorId s, findSpecRequestById? reqId s with
  | some actor, some req =>
      match findSpecEmployee? req.employeeId s with
      | none => (s, 404)
      | some owner =>
          if !authorizeLeave ⟨actor.id, actor.role⟩ .approve ⟨owner.id, owner.role⟩ then
            (s, 403)
          else
            match req.approvedById with
            | some _ => (s, 200)
            | none =>
                match evaluateLeaveRequest owner.annualTotal owner.leaveUsed req.requestedDays
                    owner.tenureMonths policy with
                | .rejected _ => (s, 422)
                | .approved _ =>
                    if owner.leaveUsed + req.requestedDays ≤ owner.annualTotal then
                      let s1 := {
                        s with
                        employees := s.employees.map fun e =>
                          if e.id == owner.id then { e with leaveUsed := e.leaveUsed + req.requestedDays } else e
                        requests := s.requests.map fun r =>
                          if r.id == req.id then { r with approvedById := some actorId } else r
                      }
                      (s1, 200)
                    else (s, 500)
  | _, _ => (s, 404)

def ownerUsedAfter (ownerId : Nat) (db : RelationalDb) : Nat :=
  match findEmployee? ownerId db with
  | some e => e.leaveUsed
  | none => 0

def specOwnerUsedAfter (ownerId : Nat) (s : MultiEntitySpecState) : Nat :=
  match findSpecEmployee? ownerId s with
  | some e => e.leaveUsed
  | none => 0

theorem specOwnerUsedAfter_project (ownerId : Nat) (db : RelationalDb) :
    specOwnerUsedAfter ownerId (projectSpec db) = ownerUsedAfter ownerId db := by
  unfold specOwnerUsedAfter ownerUsedAfter
  rw [specFindEmployee_project]
  cases findEmployee? ownerId db <;> simp [projectEmp]

structure RelationalSqlState where
  db : RelationalDb
  valid : DbValid db
  txLog : List Event
  lastStatus : Nat

def RelationalSqlStep (policy : LeavePolicy) (s : RelationalSqlState)
    (ev : TraceEvent RelationalAction) (s' : RelationalSqlState) : Prop :=
  match ev with
  | .internal =>
      ∃ tr : List Event,
        transactionSafe false tr = true ∧
        s'.db = s.db ∧
        s'.txLog = s.txLog ++ tr
  | .visible (.create actorId ownerId requestDays reqKey status usedAfter) =>
      0 < requestDays ∧
      '|' ∉ reqKey.toList ∧
      let res := runSqlCreateTx policy actorId ownerId requestDays reqKey s.db
      status = res.2 ∧
      usedAfter = ownerUsedAfter ownerId res.1 ∧
      s'.db = res.1 ∧
      s'.lastStatus = status
  | .visible (.approve actorId requestId status usedAfter) =>
      ∃ req, findRequestById? requestId s.db = some req ∧
        let res := runSqlApproveTx policy actorId requestId s.db
        status = res.2 ∧
        usedAfter = ownerUsedAfter req.employeeId res.1 ∧
        s'.db = res.1 ∧
        s'.lastStatus = status

def relationalSqlSystem (policy : LeavePolicy) :
    System RelationalSqlState (TraceEvent RelationalAction) where
  step := RelationalSqlStep policy

def MultiEntitySpecStep (policy : LeavePolicy) (a : MultiEntitySpecState)
    (ev : RelationalAction) (a' : MultiEntitySpecState) : Prop :=
  (∀ e ∈ a.employees, e.leaveUsed ≤ e.annualTotal) ∧
  match ev with
  | .create actorId ownerId requestDays reqKey status usedAfter =>
      0 < requestDays ∧
      '|' ∉ reqKey.toList ∧
      let res := specCreateStep policy actorId ownerId requestDays reqKey a
      a' = res.1 ∧
      status = res.2 ∧
      usedAfter = specOwnerUsedAfter ownerId res.1
  | .approve actorId requestId status usedAfter =>
      ∃ req, findSpecRequestById? requestId a = some req ∧
        let res := specApproveStep policy actorId requestId a
        a' = res.1 ∧
        status = res.2 ∧
        usedAfter = specOwnerUsedAfter req.employeeId res.1

def multiEntitySpecSystem (policy : LeavePolicy) :
    System MultiEntitySpecState RelationalAction where
  step := MultiEntitySpecStep policy

theorem runSqlCreateTx_matches_spec (policy : LeavePolicy) (actorId ownerId days : Nat)
    (key : String) (db : RelationalDb) (hDays : 0 < days) (hKey : '|' ∉ key.toList) :
    let res := runSqlCreateTx policy actorId ownerId days key db
    let specRes := specCreateStep policy actorId ownerId days key (projectSpec db)
    projectSpec res.1 = specRes.1 ∧ res.2 = specRes.2 := by
  unfold runSqlCreateTx specCreateStep
  rw [specFindEmployee_project, specFindEmployee_project]
  cases hA : findEmployee? actorId db <;> cases hO : findEmployee? ownerId db
  · simp
  · simp
  · simp
  · next actor owner =>
    simp only [Option.map_some, projectEmp]
    by_cases hAuth : authorizeLeave actor.party .request owner.party
    · have hAuth' : authorizeLeave ⟨actor.id, actor.role⟩ .request ⟨owner.id, owner.role⟩ = true := hAuth
      simp only [hAuth, hAuth', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [specFindRequestByKey_project]
      cases hK : findRequestByKey? ownerId key db with
      | some _ => simp
      | none =>
          simp only [Option.map_none]
          cases hEval : evaluateLeaveRequest owner.annualTotal owner.leaveUsed days owner.tenureMonths policy with
          | rejected _ => simp
          | approved _ =>
              let db1 : RelationalDb := {
                db with
                requests := db.requests ++ [⟨db.nextRequestId, ownerId, days, some key, none⟩]
                nextRequestId := db.nextRequestId + 1
              }
              have hS1 : relationalSqlAdapter.exec
                  (encodeSqlStmt (.insertRequest ownerId days (some key))) db =
                  execSqlStmt (.insertRequest ownerId days (some key)) db := by
                simp only [relationalSqlAdapter, encodeSqlStmt]
                rw [parseSqlCommand_insertRequest ownerId days key hKey]
              have hOk1 : execSqlStmt (.insertRequest ownerId days (some key)) db = .ok db1 := by
                simp [execSqlStmt, hDays, hO, hK, db1]
              have hS2 : relationalSqlAdapter.exec
                  (encodeSqlStmt (.insertAudit "leave_requested" actorId ownerId)) db1 =
                  execSqlStmt (.insertAudit "leave_requested" actorId ownerId) db1 := by
                have hEvName : '|' ∉ "leave_requested".toList := by decide
                simp only [relationalSqlAdapter, encodeSqlStmt]
                rw [parseSqlCommand_insertAudit "leave_requested" actorId ownerId hEvName]
              have hA1 : findEmployee? actorId db1 = some actor := hA
              have hO1 : findEmployee? ownerId db1 = some owner := hO
              have hOk2 : execSqlStmt (.insertAudit "leave_requested" actorId ownerId) db1 =
                  .ok { db1 with
                    audits := db1.audits ++ [⟨db1.nextAuditId, "leave_requested", actorId, ownerId⟩]
                    nextAuditId := db1.nextAuditId + 1 } := by
                simp [execSqlStmt, hA1, hO1]
              simp only [applyStatements, bind, Except.bind, hS1, hOk1, hS2, hOk2]
              simp [hDays, projectSpec, projectReq, db1]
    · have hAuthF : authorizeLeave actor.party .request owner.party = false := by
        cases h : authorizeLeave actor.party .request owner.party <;> simp_all
      have hAuthF' : authorizeLeave ⟨actor.id, actor.role⟩ .request ⟨owner.id, owner.role⟩ = false := hAuthF
      simp [hAuthF, hAuthF']

theorem runSqlApproveTx_matches_spec (policy : LeavePolicy) (actorId reqId : Nat)
    (db : RelationalDb) (hValid : DbValid db) (hNoNeg : policy.allowNegative = false) :
    let res := runSqlApproveTx policy actorId reqId db
    let specRes := specApproveStep policy actorId reqId (projectSpec db)
    projectSpec res.1 = specRes.1 ∧ res.2 = specRes.2 := by
  unfold runSqlApproveTx specApproveStep
  rw [specFindEmployee_project, specFindRequestById_project]
  cases hA : findEmployee? actorId db <;> cases hR : findRequestById? reqId db
  · simp
  · simp
  · simp
  · next actor req =>
    simp only [Option.map_some, projectReq]
    rw [specFindEmployee_project]
    cases hO : findEmployee? req.employeeId db with
    | none => simp
    | some owner =>
        have hOwnerMem := findEmployee_mem hO
        have hWithin : owner.leaveUsed ≤ owner.annualTotal :=
          hValid.balanceInvariant owner hOwnerMem.1
        simp only [Option.map_some, projectEmp]
        by_cases hAuth : authorizeLeave actor.party .approve owner.party
        · have hAuth' : authorizeLeave ⟨actor.id, actor.role⟩ .approve ⟨owner.id, owner.role⟩ = true := hAuth
          simp only [hAuth, hAuth', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hApp : req.approvedById with
          | some _ => simp
          | none =>
              simp only []
              cases hEval : evaluateLeaveRequest owner.annualTotal owner.leaveUsed
                  req.requestedDays owner.tenureMonths policy with
              | rejected _ => simp
              | approved rem =>
                  have hFits : owner.leaveUsed + req.requestedDays ≤ owner.annualTotal := by
                    have hIff := (evaluateLeaveRequest_approved_iff owner.annualTotal owner.leaveUsed
                      req.requestedDays owner.tenureMonths policy hNoNeg hWithin).mp ⟨rem, hEval⟩
                    exact hIff.2.2
                  have hS1 : relationalSqlAdapter.exec
                      (encodeSqlStmt (.consumeBalance owner.id req.requestedDays)) db =
                      execSqlStmt (.consumeBalance owner.id req.requestedDays) db := by
                    simp only [relationalSqlAdapter, encodeSqlStmt]
                    rw [parseSqlCommand_consumeBalance owner.id req.requestedDays]
                  have hOwnId : findEmployee? owner.id db = some owner := by
                    rw [hOwnerMem.2]; exact hO
                  let db1 : RelationalDb := {
                    db with
                    employees := db.employees.map fun e =>
                      if e.id == owner.id then { e with leaveUsed := e.leaveUsed + req.requestedDays } else e
                  }
                  have hOk1 : execSqlStmt (.consumeBalance owner.id req.requestedDays) db = .ok db1 := by
                    simp [execSqlStmt, hOwnId, hFits, db1]
                  have hS2 : relationalSqlAdapter.exec
                      (encodeSqlStmt (.markRequestApproved req.id actorId)) db1 =
                      execSqlStmt (.markRequestApproved req.id actorId) db1 := by
                    simp only [relationalSqlAdapter, encodeSqlStmt]
                    rw [parseSqlCommand_markApproved req.id actorId]
                  have hA1 : findEmployee? actorId db1 =
                      some (if actor.id == owner.id then { actor with leaveUsed := actor.leaveUsed + req.requestedDays } else actor) := by
                    have hAFind : db.employees.find? (fun e => e.id == actorId) = some actor := hA
                    have hMap := find?_map_preserves_key (·.id)
                      (fun e => if e.id == owner.id then { e with leaveUsed := e.leaveUsed + req.requestedDays } else e)
                      actorId (fun e => by by_cases h : e.id = owner.id <;> simp [h])
                      db.employees hAFind
                    simpa [findEmployee?, db1] using hMap
                  have hReqMem := findRequestById_mem hR
                  have hR1 : findRequestById? req.id db1 = some req := by
                    simpa [findRequestById?, db1, hReqMem.2] using hR
                  let db2 : RelationalDb := {
                    db1 with
                    requests := db1.requests.map fun r =>
                      if r.id == req.id then { r with approvedById := some actorId } else r
                  }
                  have hOk2 : execSqlStmt (.markRequestApproved req.id actorId) db1 = .ok db2 := by
                    simp [execSqlStmt, hA1, hR1, hApp, db2]
                  have hS3 : relationalSqlAdapter.exec
                      (encodeSqlStmt (.insertAudit "leave_approved" actorId owner.id)) db2 =
                      execSqlStmt (.insertAudit "leave_approved" actorId owner.id) db2 := by
                    have hEvName : '|' ∉ "leave_approved".toList := by decide
                    simp only [relationalSqlAdapter, encodeSqlStmt]
                    rw [parseSqlCommand_insertAudit "leave_approved" actorId owner.id hEvName]
                  have hA2 : findEmployee? actorId db2 = findEmployee? actorId db1 := rfl
                  have hO2 : findEmployee? owner.id db2 =
                      some { owner with leaveUsed := owner.leaveUsed + req.requestedDays } := by
                    have hOFind : db.employees.find? (fun e => e.id == owner.id) = some owner := hOwnId
                    have hMap := find?_map_preserves_key (·.id)
                      (fun e => if e.id == owner.id then { e with leaveUsed := e.leaveUsed + req.requestedDays } else e)
                      owner.id (fun e => by by_cases h : e.id = owner.id <;> simp [h])
                      db.employees hOFind
                    simpa [findEmployee?, db2, db1] using hMap
                  have hOk3 : execSqlStmt (.insertAudit "leave_approved" actorId owner.id) db2 =
                      .ok { db2 with
                        audits := db2.audits ++ [⟨db2.nextAuditId, "leave_approved", actorId, owner.id⟩]
                        nextAuditId := db2.nextAuditId + 1 } := by
                    simp [execSqlStmt, hA2, hA1, hO2]
                  simp only [applyStatements, bind, Except.bind, hS1, hOk1, hS2, hOk2, hS3, hOk3]
                  simp only [hFits, ↓reduceIte, projectSpec, db2, db1]
                  constructor
                  · congr 1
                    · rw [List.map_map, List.map_map]
                      congr 1; funext e
                      by_cases he : e.id = owner.id <;> simp [projectEmp, he]
                    · rw [List.map_map, List.map_map]
                      congr 1; funext r
                      by_cases hr : r.id = req.id <;> simp [projectReq, hr]
                  · simp
        · have hAuthF : authorizeLeave actor.party .approve owner.party = false := by
            cases h : authorizeLeave actor.party .approve owner.party <;> simp_all
          have hAuthF' : authorizeLeave ⟨actor.id, actor.role⟩ .approve ⟨owner.id, owner.role⟩ = false := hAuthF
          simp [hAuthF, hAuthF']

theorem relationalSql_refines_multiEntitySpec (policy : LeavePolicy)
    (hNoNeg : policy.allowNegative = false) :
    WeakForwardSimulation (relationalSqlSystem policy) (multiEntitySpecSystem policy)
      (fun c a => a = projectSpec c.db) where
  internal_stutters := by
    intro cBefore aBefore cAfter hRel hStep
    rcases hStep with ⟨_, _, hDb, _⟩
    rw [hDb]; exact hRel
  visible_simulates := by
    intro cBefore aBefore ev cAfter hRel hStep
    subst aBefore
    have hBalance : ∀ e ∈ (projectSpec cBefore.db).employees, e.leaveUsed ≤ e.annualTotal := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact cBefore.valid.balanceInvariant e0 he0
    cases ev with
    | create actorId ownerId requestDays reqKey status usedAfter =>
        rcases hStep with ⟨hDays, hKey, hStatus, hUsed, hDb, _⟩
        have hMatch := runSqlCreateTx_matches_spec policy actorId ownerId requestDays reqKey
          cBefore.db hDays hKey
        refine ⟨(specCreateStep policy actorId ownerId requestDays reqKey (projectSpec cBefore.db)).1,
          ⟨hBalance, hDays, hKey, rfl, hStatus.trans hMatch.2, ?_⟩, ?_⟩
        · rw [hUsed, ← hMatch.1, specOwnerUsedAfter_project]
        · rw [hDb]; exact hMatch.1.symm
    | approve actorId requestId status usedAfter =>
        rcases hStep with ⟨req, hReq, hStatus, hUsed, hDb, _⟩
        have hSpecReq : findSpecRequestById? requestId (projectSpec cBefore.db) = some (projectReq req) := by
          rw [specFindRequestById_project, hReq]; rfl
        have hMatch := runSqlApproveTx_matches_spec policy actorId requestId
          cBefore.db cBefore.valid hNoNeg
        refine ⟨(specApproveStep policy actorId requestId (projectSpec cBefore.db)).1,
          ⟨hBalance, projectReq req, hSpecReq, rfl, hStatus.trans hMatch.2, ?_⟩, ?_⟩
        · rw [hUsed, ← hMatch.1, specOwnerUsedAfter_project]; rfl
        · rw [hDb]; exact hMatch.1.symm

theorem relationalSql_preserves_db_and_within_balance (policy : LeavePolicy)
    (hNoNeg : policy.allowNegative = false)
    {events : List (TraceEvent RelationalAction)}
    {cBefore cAfter : RelationalSqlState}
    (hExec : Executes (relationalSqlSystem policy) events cBefore cAfter) :
    DbValid cAfter.db ∧
    (∀ e ∈ cAfter.db.employees, e.leaveUsed ≤ e.annualTotal) ∧
    ∃ aAfter,
      Executes (multiEntitySpecSystem policy) (visibleTrace events) (projectSpec cBefore.db) aAfter ∧
      aAfter = projectSpec cAfter.db := by
  obtain ⟨aAfter, hAbs, hRel⟩ :=
    weakForwardSimulation_executes (relationalSql_refines_multiEntitySpec policy hNoNeg) rfl hExec
  exact ⟨cAfter.valid, cAfter.valid.balanceInvariant, aAfter, hAbs, hRel⟩

/-! ## Part 5: Direct Bridge to Compiled Level 2 `LeaveSqlWorkflow` -/

theorem leaveSqlWorkflow_request_eligible_eval
    (totalDays usedDays reqDays tenureMonths minTenure : Int) :
    evalCore LeaveSqlWorkflow._pureCoreProg 1000 []
      (.call "LeaveSqlWorkflow.request_eligible?"
        [.lit (.int totalDays), .lit (.int usedDays), .lit (.int reqDays),
         .lit (.int tenureMonths), .lit (.int minTenure)]) =
      .ok (.bool (decide (0 < reqDays ∧ minTenure ≤ tenureMonths ∧ usedDays + reqDays ≤ totalDays))) := by
  have hFuel8 :
      evalCore LeaveSqlWorkflow._pureCoreProg 8 []
        (.call "LeaveSqlWorkflow.request_eligible?"
          [.lit (.int totalDays), .lit (.int usedDays), .lit (.int reqDays),
           .lit (.int tenureMonths), .lit (.int minTenure)]) =
        .ok (.bool (decide (0 < reqDays ∧ minTenure ≤ tenureMonths ∧ usedDays + reqDays ≤ totalDays))) := by
    by_cases h1 : 0 < reqDays <;>
    by_cases h2 : minTenure ≤ tenureMonths <;>
    by_cases h3 : usedDays + reqDays ≤ totalDays <;>
    simp [LeaveSqlWorkflow._pureCoreProg, evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      Semantics.evalCases, Program.findDecl?, bindMany, lookupEnv, evalLit, evalPrim,
      Val.view, ValueView.ctorFields?, bind, Except.bind, h1, h2, h3]
  exact evalCore_fuel_mono LeaveSqlWorkflow._pureCoreProg [] _ _ (by decide : 8 ≤ 1000) hFuel8

theorem imported_create_request_tx_refines_db
    (empId totalDays usedDays reqDays tenureMonths minTenure : Nat) (reqKey : String)
    (hKey : '|' ∉ reqKey.toList)
    (db0 : RelationalDb) (hValid : DbValid db0)
    {emp : SqlEmployeeRow} (hEmp : findEmployee? empId db0 = some emp) :
    (findRequestByKey? empId reqKey db0 ≠ none →
      ∃ tr,
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.create_request_tx empId totalDays usedDays reqDays tenureMonths minTenure reqKey)
          ⟨.outside db0, []⟩ =
          .returned "replayed" ⟨.outside db0, tr⟩ ∧
        DbValid db0 ∧ transactionSafe false tr = true) ∧
    (findRequestByKey? empId reqKey db0 = none →
      ¬ (0 < reqDays ∧ minTenure ≤ tenureMonths ∧ usedDays + reqDays ≤ totalDays) →
      ∃ tr,
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.create_request_tx empId totalDays usedDays reqDays tenureMonths minTenure reqKey)
          ⟨.outside db0, []⟩ =
          .raised "rejected_policy" ⟨.outside db0, tr⟩ ∧
        DbValid db0 ∧ transactionSafe false tr = true) ∧
    (findRequestByKey? empId reqKey db0 = none →
      0 < reqDays → minTenure ≤ tenureMonths → usedDays + reqDays ≤ totalDays →
      ∃ db' tr,
        applyStatements relationalSqlAdapter.exec
          [encodeSqlStmt (.insertRequest empId reqDays (some reqKey)),
           encodeSqlStmt (.insertAudit "leave_requested" empId empId)] db0 = .ok db' ∧
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.create_request_tx empId totalDays usedDays reqDays tenureMonths minTenure reqKey)
          ⟨.outside db0, []⟩ =
          .returned "created" ⟨.outside db', tr⟩ ∧
        DbValid db' ∧ transactionSafe false tr = true) := by
  have hEval := leaveSqlWorkflow_request_eligible_eval totalDays usedDays reqDays tenureMonths minTenure
  have hRead :
      readSqlQuery ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey) db0 =
        (findRequestByKey? empId reqKey db0).map (fun r => Nat.repr r.id) := by
    rw [show (empId : Int) = Int.ofNat empId from rfl, intRepr_ofNat]
    exact readSqlQuery_reqByKey empId reqKey db0 hKey
  refine ⟨?_, ?_, ?_⟩
  · intro hFound
    cases hK : findRequestByKey? empId reqKey db0 with
    | none => exact absurd hK hFound
    | some req =>
        refine ⟨[Request.event .beginTransaction,
          Request.event (.databaseRead ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey)),
          Request.event .commitTransaction], ?_, hValid,
          by simp [transactionSafe, Request.event]⟩
        simp [LeaveSqlWorkflow.create_request_tx, run, hEval, strictTransactionHandler,
          relationalSqlAdapter, currentVisibleStore, hRead, hK]
  · intro hNone hFail
    have hCond : ¬ ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) := by omega
    have hCondFalse : decide ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) = false := decide_eq_false hCond
    have hAdapterRead :
        relationalSqlAdapter.read ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey) db0 = none := by
      simp only [relationalSqlAdapter, hRead, hNone]; rfl
    refine ⟨[Request.event .beginTransaction,
      Request.event (.databaseRead ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey)),
      Request.event .rollbackTransaction], ?_, hValid,
      by simp [transactionSafe, Request.event]⟩
    dsimp only [LeaveSqlWorkflow.create_request_tx]
    rw [run, hEval]
    dsimp only
    simp only [run, strictTransactionHandler, currentVisibleStore,
      hAdapterRead, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hCondFalse, Bool.not_false]
    simp
  · intro hNone hPos hTen hBal
    have hCond : (0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays := by omega
    have hCondTrue : decide ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) = true := decide_eq_true hCond
    have hAdapterRead :
        relationalSqlAdapter.read ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey) db0 = none := by
      simp only [relationalSqlAdapter, hRead, hNone]; rfl
    let db1 : RelationalDb := {
      db0 with
      requests := db0.requests ++ [⟨db0.nextRequestId, empId, reqDays, some reqKey, none⟩]
      nextRequestId := db0.nextRequestId + 1
    }
    have hOk1Nat : relationalSqlAdapter.exec
        ("INSERT_REQ|" ++ Nat.repr empId ++ "|" ++ Nat.repr reqDays ++ "|" ++ reqKey) db0 = .ok db1 := by
      simp only [relationalSqlAdapter]
      rw [parseSqlCommand_insertRequest empId reqDays reqKey hKey]
      simp [execSqlStmt, hPos, hEmp, hNone, db1]
    have hOk1 : relationalSqlAdapter.exec
        ((((("INSERT_REQ|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (reqDays : Int)) ++ "|") ++ reqKey) db0 =
        .ok db1 := by
      rw [show (empId : Int) = Int.ofNat empId from rfl,
          show (reqDays : Int) = Int.ofNat reqDays from rfl,
          intRepr_ofNat, intRepr_ofNat]
      exact hOk1Nat
    let db2 : RelationalDb := {
      db1 with
      audits := db1.audits ++ [⟨db1.nextAuditId, "leave_requested", empId, empId⟩]
      nextAuditId := db1.nextAuditId + 1
    }
    have hEmp1 : findEmployee? empId db1 = some emp := hEmp
    have hEv : '|' ∉ "leave_requested".toList := by decide
    have hJoinReq : ("INSERT_AUDIT|leave_requested|" : String) = "INSERT_AUDIT|" ++ "leave_requested" ++ "|" := by decide
    have hOk2Apply : relationalSqlAdapter.exec
        ("INSERT_AUDIT|" ++ "leave_requested" ++ "|" ++ Nat.repr empId ++ "|" ++ Nat.repr empId) db1 = .ok db2 := by
      simp only [relationalSqlAdapter]
      rw [parseSqlCommand_insertAudit "leave_requested" empId empId hEv]
      simp [execSqlStmt, hEmp1, db2]
    have hOk2 : relationalSqlAdapter.exec
        ((("INSERT_AUDIT|leave_requested|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (empId : Int)) db1 =
        .ok db2 := by
      rw [show (empId : Int) = Int.ofNat empId from rfl, intRepr_ofNat]
      rw [hJoinReq]
      simpa only [String.append_assoc] using hOk2Apply
    have hApply :
        applyStatements relationalSqlAdapter.exec
          [encodeSqlStmt (.insertRequest empId reqDays (some reqKey)),
           encodeSqlStmt (.insertAudit "leave_requested" empId empId)] db0 = .ok db2 := by
      simp only [applyStatements, bind, Except.bind, encodeSqlStmt, hOk1Nat, hOk2Apply]
    let trCreate : List Event := [
      Request.event .beginTransaction,
      Request.event (.databaseRead ((("REQ_BY_KEY|" ++ Int.repr (empId : Int)) ++ "|") ++ reqKey)),
      Request.event (.databaseExecute ((((("INSERT_REQ|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (reqDays : Int)) ++ "|") ++ reqKey)),
      Request.event (.databaseExecute ((("INSERT_AUDIT|leave_requested|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (empId : Int))),
      Request.event .commitTransaction
    ]
    have hRun :
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.create_request_tx empId totalDays usedDays reqDays tenureMonths minTenure reqKey)
          ⟨.outside db0, []⟩ =
          .returned "created" ⟨.outside db2, trCreate⟩ := by
      dsimp only [LeaveSqlWorkflow.create_request_tx]
      rw [run, hEval]
      dsimp only
      simp only [run, strictTransactionHandler, currentVisibleStore,
        hAdapterRead, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hCondTrue, Bool.not_true]
      simp [hOk1, hOk2, trCreate]
    have hSafe := strictSqlTransaction_preserves_dbValid 10
      (LeaveSqlWorkflow.create_request_tx empId totalDays usedDays reqDays tenureMonths minTenure reqKey)
      db0 hValid
    have hFinal := hSafe.1 "created" db2 trCreate hRun
    exact ⟨db2, trCreate, hApply, hRun, hFinal.1, hFinal.2⟩

theorem imported_approve_request_tx_refines_db
    (actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure : Nat)
    (db0 : RelationalDb) (hValid : DbValid db0)
    {actor emp : SqlEmployeeRow} {req : SqlLeaveRequestRow}
    (hActor : findEmployee? actorId db0 = some actor)
    (hEmp : findEmployee? empId db0 = some emp)
    (hReq : findRequestById? reqId db0 = some req)
    (hReqUnapproved : req.approvedById = none)
    (hFitsDb : emp.leaveUsed + reqDays ≤ emp.annualTotal) :
    (∃ tr,
      run (strictTransactionHandler relationalSqlAdapter) 10
        (LeaveSqlWorkflow.approve_request_tx false actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure false)
        ⟨.outside db0, []⟩ =
        .returned "forbidden" ⟨.outside db0, tr⟩ ∧
      DbValid db0 ∧ transactionSafe false tr = true) ∧
    (∃ tr,
      run (strictTransactionHandler relationalSqlAdapter) 10
        (LeaveSqlWorkflow.approve_request_tx true actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure true)
        ⟨.outside db0, []⟩ =
        .returned "replayed" ⟨.outside db0, tr⟩ ∧
      DbValid db0 ∧ transactionSafe false tr = true) ∧
    (¬ (0 < reqDays ∧ minTenure ≤ tenureMonths ∧ usedDays + reqDays ≤ totalDays) →
      ∃ tr,
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.approve_request_tx true actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure false)
          ⟨.outside db0, []⟩ =
          .raised "rejected_balance" ⟨.outside db0, tr⟩ ∧
        DbValid db0 ∧ transactionSafe false tr = true) ∧
    (0 < reqDays → minTenure ≤ tenureMonths → usedDays + reqDays ≤ totalDays →
      ∃ db' tr,
        applyStatements relationalSqlAdapter.exec
          [encodeSqlStmt (.consumeBalance empId reqDays),
           encodeSqlStmt (.markRequestApproved reqId actorId),
           encodeSqlStmt (.insertAudit "leave_approved" actorId empId)] db0 = .ok db' ∧
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.approve_request_tx true actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure false)
          ⟨.outside db0, []⟩ =
          .returned "approved" ⟨.outside db', tr⟩ ∧
        DbValid db' ∧ transactionSafe false tr = true) := by
  have hEval := leaveSqlWorkflow_request_eligible_eval totalDays usedDays reqDays tenureMonths minTenure
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨[], ?_, hValid, rfl⟩
    simp [LeaveSqlWorkflow.approve_request_tx, run]
  · refine ⟨[Request.event .beginTransaction, Request.event .commitTransaction], ?_, hValid, by decide⟩
    simp [LeaveSqlWorkflow.approve_request_tx, run, strictTransactionHandler]
  · intro hFail
    have hCond : ¬ ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) := by omega
    have hCondFalse : decide ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) = false := decide_eq_false hCond
    refine ⟨[Request.event .beginTransaction, Request.event .rollbackTransaction], ?_, hValid,
      by simp [transactionSafe, Request.event]⟩
    dsimp only [LeaveSqlWorkflow.approve_request_tx]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [run]
    simp only [strictTransactionHandler]
    rw [run]
    simp only [hEval, hCondFalse, Bool.not_false, ↓reduceIte]
    simp [run, strictTransactionHandler]
  · intro hPos hTen hBal
    have hCond : (0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays := by omega
    have hCondTrue : decide ((0 : Int) < reqDays ∧ (minTenure : Int) ≤ tenureMonths ∧
        (usedDays : Int) + reqDays ≤ totalDays) = true := decide_eq_true hCond
    let db1 : RelationalDb := {
      db0 with
      employees := db0.employees.map fun e =>
        if e.id == empId then { e with leaveUsed := e.leaveUsed + reqDays } else e
    }
    have hOk1Nat : relationalSqlAdapter.exec
        ("CONSUME_BALANCE|" ++ Nat.repr empId ++ "|" ++ Nat.repr reqDays) db0 = .ok db1 := by
      simp only [relationalSqlAdapter]
      rw [parseSqlCommand_consumeBalance empId reqDays]
      simp [execSqlStmt, hEmp, hFitsDb, db1]
    have hOk1 : relationalSqlAdapter.exec
        ((("CONSUME_BALANCE|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (reqDays : Int)) db0 =
        .ok db1 := by
      rw [show (empId : Int) = Int.ofNat empId from rfl,
          show (reqDays : Int) = Int.ofNat reqDays from rfl,
          intRepr_ofNat, intRepr_ofNat]
      exact hOk1Nat
    have hAct1 : findEmployee? actorId db1 =
        some (if actor.id == empId then { actor with leaveUsed := actor.leaveUsed + reqDays } else actor) := by
      have hAFind : db0.employees.find? (fun e => e.id == actorId) = some actor := hActor
      have hMap := find?_map_preserves_key (·.id)
        (fun e => if e.id == empId then { e with leaveUsed := e.leaveUsed + reqDays } else e)
        actorId (fun e => by by_cases h : e.id = empId <;> simp [h])
        db0.employees hAFind
      simpa [findEmployee?, db1] using hMap
    have hReq1 : findRequestById? reqId db1 = some req := hReq
    let db2 : RelationalDb := {
      db1 with
      requests := db1.requests.map fun r =>
        if r.id == reqId then { r with approvedById := some actorId } else r
    }
    have hOk2Nat : relationalSqlAdapter.exec
        ("MARK_APPROVED|" ++ Nat.repr reqId ++ "|" ++ Nat.repr actorId) db1 = .ok db2 := by
      simp only [relationalSqlAdapter]
      rw [parseSqlCommand_markApproved reqId actorId]
      simp [execSqlStmt, hAct1, hReq1, hReqUnapproved, db2]
    have hOk2 : relationalSqlAdapter.exec
        ((("MARK_APPROVED|" ++ Int.repr (reqId : Int)) ++ "|") ++ Int.repr (actorId : Int)) db1 =
        .ok db2 := by
      rw [show (reqId : Int) = Int.ofNat reqId from rfl,
          show (actorId : Int) = Int.ofNat actorId from rfl,
          intRepr_ofNat, intRepr_ofNat]
      exact hOk2Nat
    have hAct2 : findEmployee? actorId db2 = findEmployee? actorId db1 := rfl
    have hEmp2 : findEmployee? empId db2 = some { emp with leaveUsed := emp.leaveUsed + reqDays } := by
      have hEFind : db0.employees.find? (fun e => e.id == empId) = some emp := hEmp
      have hEmpEq : emp.id = empId := by
        simpa [beq_iff_eq] using List.find?_some hEmp
      have hMap := find?_map_preserves_key (·.id)
        (fun e => if e.id == empId then { e with leaveUsed := e.leaveUsed + reqDays } else e)
        empId (fun e => by by_cases h : e.id = empId <;> simp [h])
        db0.employees hEFind
      simpa [findEmployee?, db2, db1, hEmpEq] using hMap
    let db3 : RelationalDb := {
      db2 with
      audits := db2.audits ++ [⟨db2.nextAuditId, "leave_approved", actorId, empId⟩]
      nextAuditId := db2.nextAuditId + 1
    }
    have hEv : '|' ∉ "leave_approved".toList := by decide
    have hJoinApp : ("INSERT_AUDIT|leave_approved|" : String) = "INSERT_AUDIT|" ++ "leave_approved" ++ "|" := by decide
    have hOk3Apply : relationalSqlAdapter.exec
        ("INSERT_AUDIT|" ++ "leave_approved" ++ "|" ++ Nat.repr actorId ++ "|" ++ Nat.repr empId) db2 = .ok db3 := by
      simp only [relationalSqlAdapter]
      rw [parseSqlCommand_insertAudit "leave_approved" actorId empId hEv]
      simp [execSqlStmt, hAct2, hAct1, hEmp2, db3]
    have hOk3 : relationalSqlAdapter.exec
        ((("INSERT_AUDIT|leave_approved|" ++ Int.repr (actorId : Int)) ++ "|") ++ Int.repr (empId : Int)) db2 =
        .ok db3 := by
      rw [show (actorId : Int) = Int.ofNat actorId from rfl,
          show (empId : Int) = Int.ofNat empId from rfl,
          intRepr_ofNat, intRepr_ofNat]
      rw [hJoinApp]
      simpa only [String.append_assoc] using hOk3Apply
    have hApply :
        applyStatements relationalSqlAdapter.exec
          [encodeSqlStmt (.consumeBalance empId reqDays),
           encodeSqlStmt (.markRequestApproved reqId actorId),
           encodeSqlStmt (.insertAudit "leave_approved" actorId empId)] db0 = .ok db3 := by
      simp only [applyStatements, bind, Except.bind, encodeSqlStmt, hOk1Nat, hOk2Nat, hOk3Apply]
    let trApprove : List Event := [
      Request.event .beginTransaction,
      Request.event (.databaseExecute ((("CONSUME_BALANCE|" ++ Int.repr (empId : Int)) ++ "|") ++ Int.repr (reqDays : Int))),
      Request.event (.databaseExecute ((("MARK_APPROVED|" ++ Int.repr (reqId : Int)) ++ "|") ++ Int.repr (actorId : Int))),
      Request.event (.databaseExecute ((("INSERT_AUDIT|leave_approved|" ++ Int.repr (actorId : Int)) ++ "|") ++ Int.repr (empId : Int))),
      Request.event .commitTransaction
    ]
    have hRun :
        run (strictTransactionHandler relationalSqlAdapter) 10
          (LeaveSqlWorkflow.approve_request_tx true actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure false)
          ⟨.outside db0, []⟩ =
          .returned "approved" ⟨.outside db3, trApprove⟩ := by
      dsimp only [LeaveSqlWorkflow.approve_request_tx]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [run]
      simp only [strictTransactionHandler]
      rw [run]
      simp only [hEval, hCondTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp [run, strictTransactionHandler, hOk1, hOk2, hOk3, trApprove]
    have hSafe := strictSqlTransaction_preserves_dbValid 10
      (LeaveSqlWorkflow.approve_request_tx true actorId empId reqId totalDays usedDays reqDays tenureMonths minTenure false)
      db0 hValid
    have hFinal := hSafe.1 "approved" db3 trApprove hRun
    exact ⟨db3, trApprove, hApply, hRun, hFinal.1, hFinal.2⟩

/-! ## Part 6: Concurrent Interleaving Schedules (Lock-Serialized vs Unlocked TOCTOU) -/

inductive WorkerPhase where
  | idle
  | checkedBalance (actorId reqId ownerId observedUsed : Nat)
  deriving Repr, BEq

structure ConcurrentState where
  db : RelationalDb
  w0 : WorkerPhase
  w1 : WorkerPhase
  lockOwner : Option Bool
  deriving Repr, BEq

def workerPhase : Bool → ConcurrentState → WorkerPhase
  | false, s => s.w0
  | true, s => s.w1

def setWorkerPhase (w : Bool) (p : WorkerPhase) (s : ConcurrentState) : ConcurrentState :=
  match w with
  | false => { s with w0 := p }
  | true => { s with w1 := p }

def phaseFreshForDb (p : WorkerPhase) (db : RelationalDb) : Prop :=
  match p with
  | .idle => True
  | .checkedBalance _ reqId ownerId observedUsed =>
      ∃ owner req,
        findEmployee? ownerId db = some owner ∧
        findRequestById? reqId db = some req ∧
        req.employeeId = ownerId ∧
        owner.leaveUsed = observedUsed

structure LockInvariant (c : ConcurrentState) : Prop where
  valid : DbValid c.db
  lockNoneIdle : c.lockOwner = none → c.w0 = .idle ∧ c.w1 = .idle
  lockFalseExcl : c.lockOwner = some false → c.w1 = .idle ∧ phaseFreshForDb c.w0 c.db
  lockTrueExcl : c.lockOwner = some true → c.w0 = .idle ∧ phaseFreshForDb c.w1 c.db

inductive LockedStep (policy : LeavePolicy) :
    ConcurrentState → TraceEvent RelationalAction → ConcurrentState → Prop where
  | acquireAndRead (w : Bool) (actorId reqId : Nat) (c : ConcurrentState)
      (actor : SqlEmployeeRow) (req : SqlLeaveRequestRow) (owner : SqlEmployeeRow) :
      c.lockOwner = none →
      findEmployee? actorId c.db = some actor →
      findRequestById? reqId c.db = some req →
      findEmployee? req.employeeId c.db = some owner →
      LockedStep policy c .internal
        (setWorkerPhase w (.checkedBalance actorId reqId owner.id owner.leaveUsed)
          { c with lockOwner := some w })
  | commitApprove (w : Bool) (actorId reqId ownerId observedUsed status usedAfter : Nat)
      (c : ConcurrentState) :
      c.lockOwner = some w →
      workerPhase w c = .checkedBalance actorId reqId ownerId observedUsed →
      status = (runSqlApproveTx policy actorId reqId c.db).2 →
      usedAfter = ownerUsedAfter ownerId (runSqlApproveTx policy actorId reqId c.db).1 →
      LockedStep policy c (.visible (.approve actorId reqId status usedAfter))
        (setWorkerPhase w .idle
          { c with db := (runSqlApproveTx policy actorId reqId c.db).1, lockOwner := none })

/-- Inductive formulation: wraps `LockInvariant` in the state so arbitrary interleaved
    executions preserve mutual exclusion, freshness, and `DbValid`. -/
structure LockedConcurrentState where
  raw : ConcurrentState
  inv : LockInvariant raw

def lockedConcurrentSystem (policy : LeavePolicy) :
    System LockedConcurrentState (TraceEvent RelationalAction) where
  step c ev c' := LockedStep policy c.raw ev c'.raw

theorem lockedStep_preserves_lockInvariant (policy : LeavePolicy)
    {c c' : ConcurrentState} {ev : TraceEvent RelationalAction}
    (hInv : LockInvariant c) (hStep : LockedStep policy c ev c') :
    LockInvariant c' := by
  cases hStep with
  | acquireAndRead w actorId reqId c actor req owner hNone hAct hReq hOwn =>
      have ⟨hw0, hw1⟩ := hInv.lockNoneIdle hNone
      have hOwnMem := findEmployee_mem hOwn
      have hOwnId : findEmployee? owner.id c.db = some owner := by
        rw [hOwnMem.2]; exact hOwn
      have hFresh : phaseFreshForDb (.checkedBalance actorId reqId owner.id owner.leaveUsed) c.db :=
        ⟨owner, req, hOwnId, hReq, hOwnMem.2.symm, rfl⟩
      cases w
      · refine ⟨hInv.valid, by simp [setWorkerPhase], ?_, by simp [setWorkerPhase]⟩
        intro _
        refine ⟨by simpa [setWorkerPhase] using hw1, ?_⟩
        simpa [setWorkerPhase] using hFresh
      · refine ⟨hInv.valid, by simp [setWorkerPhase], by simp [setWorkerPhase], ?_⟩
        intro _
        refine ⟨by simpa [setWorkerPhase] using hw0, ?_⟩
        simpa [setWorkerPhase] using hFresh
  | commitApprove w actorId reqId ownerId observedUsed status usedAfter c hLock hPhase _ _ =>
      cases w <;> simp only [setWorkerPhase]
      · have ⟨hw1, _⟩ := hInv.lockFalseExcl hLock
        refine ⟨runSqlApproveTx_preserves_dbValid policy actorId reqId c.db hInv.valid,
          ?_, by simp, by simp⟩
        intro _
        exact ⟨rfl, hw1⟩
      · have ⟨hw0, _⟩ := hInv.lockTrueExcl hLock
        refine ⟨runSqlApproveTx_preserves_dbValid policy actorId reqId c.db hInv.valid,
          ?_, by simp, by simp⟩
        intro _
        exact ⟨hw0, rfl⟩

theorem lockedConcurrent_refines_sequential (policy : LeavePolicy)
    (hNoNeg : policy.allowNegative = false) :
    WeakForwardSimulation (lockedConcurrentSystem policy) (multiEntitySpecSystem policy)
      (fun c a => a = projectSpec c.raw.db) where
  internal_stutters := by
    intro cBefore aBefore cAfter hRel hStep
    rcases cBefore with ⟨cBeforeRaw, cBeforeInv⟩
    rcases cAfter with ⟨cAfterRaw, cAfterInv⟩
    dsimp only at hRel hStep ⊢
    cases hStep with
    | acquireAndRead w _ _ _ _ _ _ _ _ _ _ =>
        cases w <;> simpa only [setWorkerPhase] using hRel
  visible_simulates := by
    intro cBefore aBefore ev cAfter hRel hStep
    rcases cBefore with ⟨cBeforeRaw, cBeforeInv⟩
    rcases cAfter with ⟨cAfterRaw, cAfterInv⟩
    dsimp only at hRel hStep ⊢
    subst aBefore
    have hBalance : ∀ e ∈ (projectSpec cBeforeRaw.db).employees, e.leaveUsed ≤ e.annualTotal := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact cBeforeInv.valid.balanceInvariant e0 he0
    cases hStep with
    | commitApprove w actorId reqId ownerId observedUsed status usedAfter _ hLock hPhase hStatus hUsed =>
        have hFresh : phaseFreshForDb (workerPhase w cBeforeRaw) cBeforeRaw.db := by
          cases w
          · exact (cBeforeInv.lockFalseExcl hLock).2
          · exact (cBeforeInv.lockTrueExcl hLock).2
        rw [hPhase] at hFresh
        rcases hFresh with ⟨owner, req, _, hReq, hReqEmp, _⟩
        have hSpecReq : findSpecRequestById? reqId (projectSpec cBeforeRaw.db) = some (projectReq req) := by
          rw [specFindRequestById_project, hReq]; rfl
        have hMatch := runSqlApproveTx_matches_spec policy actorId reqId
          cBeforeRaw.db cBeforeInv.valid hNoNeg
        have hAfterDb :
            (setWorkerPhase w .idle { cBeforeRaw with db := (runSqlApproveTx policy actorId reqId cBeforeRaw.db).1, lockOwner := none }).db =
              (runSqlApproveTx policy actorId reqId cBeforeRaw.db).1 := by
          cases w <;> rfl
        refine ⟨(specApproveStep policy actorId reqId (projectSpec cBeforeRaw.db)).1,
          ⟨hBalance, projectReq req, hSpecReq, rfl, hStatus.trans hMatch.2, ?_⟩, ?_⟩
        · rw [hUsed, ← hReqEmp, ← hMatch.1, specOwnerUsedAfter_project]; rfl
        · cases w <;> exact hMatch.1.symm

theorem lockedConcurrent_preserves_within_balance (policy : LeavePolicy)
    (hNoNeg : policy.allowNegative = false)
    {events : List (TraceEvent RelationalAction)}
    {cBefore cAfter : LockedConcurrentState}
    (hExec : Executes (lockedConcurrentSystem policy) events cBefore cAfter) :
    DbValid cAfter.raw.db ∧
    (∀ e ∈ cAfter.raw.db.employees, e.leaveUsed ≤ e.annualTotal) ∧
    ∃ aAfter,
      Executes (multiEntitySpecSystem policy) (visibleTrace events)
        (projectSpec cBefore.raw.db) aAfter ∧
      aAfter = projectSpec cAfter.raw.db := by
  obtain ⟨aAfter, hAbs, hRel⟩ :=
    weakForwardSimulation_executes (lockedConcurrent_refines_sequential policy hNoNeg) rfl hExec
  exact ⟨cAfter.inv.valid, cAfter.inv.valid.balanceInvariant, aAfter, hAbs, hRel⟩

/-- Lock-free TOCTOU concurrent approval model: a worker reads `owner.leaveUsed` and
    checks `owner.leaveUsed + req.requestedDays ≤ owner.annualTotal` BEFORE acquiring any
    row lock, then later applies `consumeBalance` blindly via `leave_used := leave_used + delta`. -/
inductive UnlockedStep (policy : LeavePolicy) :
    ConcurrentState → Nat → ConcurrentState → Prop where
  | readCheck (w : Bool) (actorId reqId : Nat) (c : ConcurrentState)
      (actor : SqlEmployeeRow) (req : SqlLeaveRequestRow) (owner : SqlEmployeeRow) :
      workerPhase w c = .idle →
      findEmployee? actorId c.db = some actor →
      findRequestById? reqId c.db = some req →
      findEmployee? req.employeeId c.db = some owner →
      authorizeLeave actor.party .approve owner.party = true →
      req.approvedById = none →
      (∃ rem, evaluateLeaveRequest owner.annualTotal owner.leaveUsed req.requestedDays
          owner.tenureMonths policy = .approved rem) →
      UnlockedStep policy c 0
        (setWorkerPhase w (.checkedBalance actorId reqId owner.id owner.leaveUsed) c)
  | blindCommit (w : Bool) (actorId reqId ownerId observedUsed : Nat) (c : ConcurrentState)
      (req : SqlLeaveRequestRow) :
      workerPhase w c = .checkedBalance actorId reqId ownerId observedUsed →
      findRequestById? reqId c.db = some req →
      UnlockedStep policy c 1
        (setWorkerPhase w .idle {
          c with
          db := {
            c.db with
            employees := c.db.employees.map fun e =>
              if e.id == ownerId then { e with leaveUsed := e.leaveUsed + req.requestedDays } else e
            requests := c.db.requests.map fun r =>
              if r.id == reqId then { r with approvedById := some actorId } else r
          }
        })

def unlockedConcurrentSystem (policy : LeavePolicy) : System ConcurrentState Nat where
  step := UnlockedStep policy

/-- Constructive TOCTOU violation theorem: from a valid relational DB with `annualTotal = 4`,
    `leaveUsed = 0`, and two 3-day pending requests, two concurrent unlocked workers both
    pass the balance check and commit `leaveUsed = 6 > 4`, breaking `balanceInvariant`. -/
theorem unlocked_toctou_race_exists :
    ∃ (policy : LeavePolicy) (db0 : RelationalDb) (cFinal : ConcurrentState) (tr : List Nat),
      policy.allowNegative = false ∧
      DbValid db0 ∧
      Executes (unlockedConcurrentSystem policy) tr ⟨db0, .idle, .idle, none⟩ cFinal ∧
      ∃ e ∈ cFinal.db.employees, ¬ (e.leaveUsed ≤ e.annualTotal) := by
  let policy : LeavePolicy := ⟨5, 6, false⟩
  let emp1 : SqlEmployeeRow := ⟨1, .member ⟨"eng"⟩, 12, 4, 0⟩
  let mgr2 : SqlEmployeeRow := ⟨2, .manager ⟨"eng"⟩, 24, 10, 0⟩
  let req10 : SqlLeaveRequestRow := ⟨10, 1, 3, some "k1", none⟩
  let req11 : SqlLeaveRequestRow := ⟨11, 1, 3, some "k2", none⟩
  let db0 : RelationalDb := ⟨[emp1, mgr2], [req10, req11], [], 12, 1⟩
  have hValid0 : DbValid db0 := by
    refine {
      empPkUnique := by decide
      reqPkUnique := by decide
      auditPkUnique := by decide
      reqIdFresh := ?_
      auditIdFresh := by intro a ha; cases ha
      reqFkEmployee := ?_
      reqFkApprover := ?_
      auditFkActor := by intro a ha; cases ha
      auditFkEmployee := by intro a ha; cases ha
      reqKeyUnique := ?_
      reqDaysPositive := ?_
      balanceInvariant := ?_
    }
    · intro r hr
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    · intro r hr
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨emp1, by simp [db0], rfl⟩
    · intro r hr aid hAid
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hAid
    · intro r1 hr1 r2 hr2 k hk1 hk2 _
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at hr1 hr2
      rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
      · rfl
      · simp [req10, req11] at hk1 hk2; rw [← hk1] at hk2; simp at hk2
      · simp [req10, req11] at hk1 hk2; rw [← hk1] at hk2; simp at hk2
      · rfl
    · intro r hr
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    · intro e he
      simp only [db0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
  let c0 : ConcurrentState := ⟨db0, .idle, .idle, none⟩
  let c1 : ConcurrentState :=
    setWorkerPhase false (.checkedBalance 2 10 1 0) c0
  let c2 : ConcurrentState :=
    setWorkerPhase true (.checkedBalance 2 11 1 0) c1
  let c3 : ConcurrentState :=
    setWorkerPhase false .idle {
      c2 with
      db := {
        c2.db with
        employees := c2.db.employees.map fun e =>
          if e.id == 1 then { e with leaveUsed := e.leaveUsed + 3 } else e
        requests := c2.db.requests.map fun r =>
          if r.id == 10 then { r with approvedById := some 2 } else r
      }
    }
  let c4 : ConcurrentState :=
    setWorkerPhase true .idle {
      c3 with
      db := {
        c3.db with
        employees := c3.db.employees.map fun e =>
          if e.id == 1 then { e with leaveUsed := e.leaveUsed + 3 } else e
        requests := c3.db.requests.map fun r =>
          if r.id == 11 then { r with approvedById := some 2 } else r
      }
    }
  have hAuth21 : authorizeLeave mgr2.party .approve emp1.party = true := by
    simp [SqlEmployeeRow.party, mgr2, emp1, authorizeLeave, supervises]
    rfl
  have hS1 : UnlockedStep policy c0 0 c1 :=
    UnlockedStep.readCheck false 2 10 c0 mgr2 req10 emp1 rfl
      rfl rfl rfl hAuth21 rfl ⟨1, rfl⟩
  have hS2 : UnlockedStep policy c1 0 c2 :=
    UnlockedStep.readCheck true 2 11 c1 mgr2 req11 emp1 rfl
      rfl rfl rfl hAuth21 rfl ⟨1, rfl⟩
  have hS3 : UnlockedStep policy c2 1 c3 :=
    UnlockedStep.blindCommit false 2 10 1 0 c2 req10 rfl rfl
  have hS4 : UnlockedStep policy c3 1 c4 :=
    UnlockedStep.blindCommit true 2 11 1 0 c3 req11 rfl rfl
  have hExec : Executes (unlockedConcurrentSystem policy) [0, 0, 1, 1] c0 c4 :=
    .cons hS1 (.cons hS2 (.cons hS3 (.cons hS4 (.nil c4))))
  refine ⟨policy, db0, c4, [0, 0, 1, 1], rfl, hValid0, hExec, ?_⟩
  refine ⟨⟨1, .member ⟨"eng"⟩, 12, 4, 6⟩, by simp [c4, c3, c2, c1, c0, setWorkerPhase, db0, emp1, mgr2], by decide⟩

/-! ## Part 7: SELECT / filter / join / exists / count / NULL subset and ActiveRecord lowering

This part fixes the relational subset admitted by the Rails example and connects
an ActiveRecord-shaped query plan to an explicit predicate on the pre-state.
Only the following projections are admitted:

* point lookup by primary key (`employeeById`);
* filter by owner foreign key (`requestsFor`, `pendingFor`, `approvedFor`);
* filter by the `(employee_id, request_key)` unique key (`requestByKey`);
* `IS NULL` / `IS NOT NULL` on the nullable idempotency key;
* inner join from requests to employees on the employee foreign key;
* `EXISTS` and `COUNT` with the same predicates.

Everything else is rejected by `parseSelect?` (fail-closed). The theorems below
relate the structured query result to `List.filter` on the pre-state and show
that an ActiveRecord-shaped plan lowers to exactly that predicate. -/

inductive SelectQuery where
  | employeeById (employeeId : Nat)
  | requestsFor (employeeId : Nat)
  | requestByKey (employeeId : Nat) (key : String)
  | nullKeyFor (employeeId : Nat)
  | pendingFor (employeeId : Nat)
  | approvedFor (employeeId : Nat)
  | joinEmployee (employeeId : Nat)
  | existsRequestByKey (employeeId : Nat) (key : String)
  | countRequestsFor (employeeId : Nat)
  deriving Repr, BEq, DecidableEq

inductive SelectResult where
  | employees (rows : List SqlEmployeeRow)
  | requests (rows : List SqlLeaveRequestRow)
  | joined (rows : List (SqlLeaveRequestRow × SqlEmployeeRow))
  | count (value : Nat)
  | exists (value : Bool)
  deriving Repr, BEq

/-- Relational predicate on a request row before the query is evaluated. -/
def SelectQuery.requestPredicate : SelectQuery → SqlLeaveRequestRow → Bool
  | .requestsFor employeeId, row => row.employeeId == employeeId
  | .requestByKey employeeId key, row =>
      row.employeeId == employeeId && row.requestKey == some key
  | .nullKeyFor employeeId, row =>
      row.employeeId == employeeId && row.requestKey.isNone
  | .pendingFor employeeId, row =>
      row.employeeId == employeeId && row.approvedById.isNone
  | .approvedFor employeeId, row =>
      row.employeeId == employeeId && row.approvedById.isSome
  | .existsRequestByKey employeeId key, row =>
      row.employeeId == employeeId && row.requestKey == some key
  | .countRequestsFor employeeId, row => row.employeeId == employeeId
  | _, _ => false

def SelectQuery.eval (query : SelectQuery) (db : RelationalDb) : SelectResult :=
  match query with
  | .employeeById employeeId =>
      .employees (db.employees.filter fun e => e.id == employeeId)
  | .requestsFor employeeId =>
      .requests (db.requests.filter fun r => r.employeeId == employeeId)
  | .requestByKey employeeId key =>
      .requests (db.requests.filter fun r =>
        r.employeeId == employeeId && r.requestKey == some key)
  | .nullKeyFor employeeId =>
      .requests (db.requests.filter fun r =>
        r.employeeId == employeeId && r.requestKey.isNone)
  | .pendingFor employeeId =>
      .requests (db.requests.filter fun r =>
        r.employeeId == employeeId && r.approvedById.isNone)
  | .approvedFor employeeId =>
      .requests (db.requests.filter fun r =>
        r.employeeId == employeeId && r.approvedById.isSome)
  | .joinEmployee employeeId =>
      .joined ((db.requests.filter fun r => r.employeeId == employeeId).filterMap fun r =>
        (findEmployee? r.employeeId db).map fun e => (r, e))
  | .existsRequestByKey employeeId key =>
      .exists (db.requests.any fun r =>
        r.employeeId == employeeId && r.requestKey == some key)
  | .countRequestsFor employeeId =>
      .count (db.requests.filter fun r => r.employeeId == employeeId).length

/-- Result correspondence: every admitted SELECT is exactly a relational filter
over the pre-state (or a projection of that filter for join/exists/count). -/
theorem selectQuery_eval_eq_filter (query : SelectQuery) (db : RelationalDb) :
    query.eval db =
      match query with
      | .employeeById employeeId =>
          .employees (db.employees.filter fun e => e.id == employeeId)
      | .requestsFor employeeId =>
          .requests (db.requests.filter fun r => r.employeeId == employeeId)
      | .requestByKey employeeId key =>
          .requests (db.requests.filter fun r =>
            r.employeeId == employeeId && r.requestKey == some key)
      | .nullKeyFor employeeId =>
          .requests (db.requests.filter fun r =>
            r.employeeId == employeeId && r.requestKey.isNone)
      | .pendingFor employeeId =>
          .requests (db.requests.filter fun r =>
            r.employeeId == employeeId && r.approvedById.isNone)
      | .approvedFor employeeId =>
          .requests (db.requests.filter fun r =>
            r.employeeId == employeeId && r.approvedById.isSome)
      | .joinEmployee employeeId =>
          .joined ((db.requests.filter fun r => r.employeeId == employeeId).filterMap fun r =>
            (findEmployee? r.employeeId db).map fun e => (r, e))
      | .existsRequestByKey employeeId key =>
          .exists (db.requests.any fun r =>
            r.employeeId == employeeId && r.requestKey == some key)
      | .countRequestsFor employeeId =>
          .count (db.requests.filter fun r => r.employeeId == employeeId).length := by
  cases query <;> rfl

/-- `find?` and `any` agree on existence for the same predicate. -/
theorem find?_isSome_eq_any {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? p).isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.find?, List.any]
      cases h : p x <;> simp [ih]

/-- ActiveRecord-shaped query plan for the admitted models. -/
inductive ActiveRecordQuery where
  | findEmployee (employeeId : Nat)
  | employeeRequests (employeeId : Nat)
  | requestByKey (employeeId : Nat) (key : String)
  | nullKeyRequests (employeeId : Nat)
  | pendingRequests (employeeId : Nat)
  | approvedRequests (employeeId : Nat)
  | joinEmployee (employeeId : Nat)
  | requestCount (employeeId : Nat)
  | requestExists (employeeId : Nat) (key : String)
  deriving Repr, BEq, DecidableEq

/-- Lower an ActiveRecord-shaped plan to the relational SELECT subset. -/
def ActiveRecordQuery.lower : ActiveRecordQuery → SelectQuery
  | .findEmployee employeeId => .employeeById employeeId
  | .employeeRequests employeeId => .requestsFor employeeId
  | .requestByKey employeeId key => .requestByKey employeeId key
  | .nullKeyRequests employeeId => .nullKeyFor employeeId
  | .pendingRequests employeeId => .pendingFor employeeId
  | .approvedRequests employeeId => .approvedFor employeeId
  | .joinEmployee employeeId => .joinEmployee employeeId
  | .requestCount employeeId => .countRequestsFor employeeId
  | .requestExists employeeId key => .existsRequestByKey employeeId key

/-- Independent ActiveRecord-style execution using the model's relational
reading: every admitted plan is a filter over the associated rows.  The
`find_by` helpers in `RelationalSqlRefinement` are proved equivalent to these
filters under `DbValid` by `findRequestByKey_isSome_eq_filter_any` below. -/
def ActiveRecordQuery.eval (query : ActiveRecordQuery) (db : RelationalDb) : SelectResult :=
  match query with
  | .findEmployee employeeId =>
      .employees (db.employees.filter fun e => e.id == employeeId)
  | .employeeRequests employeeId =>
      .requests (db.requests.filter fun r => r.employeeId == employeeId)
  | .requestByKey employeeId key =>
      .requests (db.requests.filter fun r =>
        r.employeeId == employeeId && r.requestKey == some key)
  | .nullKeyRequests employeeId =>
      .requests (db.requests.filter fun r => r.employeeId == employeeId && r.requestKey.isNone)
  | .pendingRequests employeeId =>
      .requests (db.requests.filter fun r => r.employeeId == employeeId && r.approvedById.isNone)
  | .approvedRequests employeeId =>
      .requests (db.requests.filter fun r => r.employeeId == employeeId && r.approvedById.isSome)
  | .joinEmployee employeeId =>
      .joined ((db.requests.filter fun r => r.employeeId == employeeId).filterMap fun r =>
        (findEmployee? r.employeeId db).map fun e => (r, e))
  | .requestCount employeeId =>
      .count (db.requests.filter fun r => r.employeeId == employeeId).length
  | .requestExists employeeId key =>
      .exists (db.requests.any fun r =>
        r.employeeId == employeeId && r.requestKey == some key)

/-- Lowering preserves the ActiveRecord result for every pre-state, valid or
invalid: the only premise is membership in the admitted query subset. -/
theorem activeRecordQuery_lowering_preserves_result (query : ActiveRecordQuery)
    (db : RelationalDb) :
    query.eval db = query.lower.eval db := by
  cases query <;>
    simp [ActiveRecordQuery.eval, ActiveRecordQuery.lower, SelectQuery.eval]

/-- The model helper `find_by(request_key:)` observes the same existence as the
filtered relation.  This is the bridge from ActiveRecord point lookup to the
relational predicate; uniqueness is only needed to claim a singleton result. -/
theorem findRequestByKey_isSome_eq_filter_any (employeeId : Nat) (key : String)
    (db : RelationalDb) :
    (findRequestByKey? employeeId key db).isSome =
      (db.requests.any fun r => r.employeeId == employeeId && r.requestKey == some key) := by
  simpa [findRequestByKey?] using
    find?_isSome_eq_any (fun r => r.employeeId == employeeId && r.requestKey == some key)
      db.requests

/-- Under the enforced unique key, the filtered relation identifies rows by
primary key: it is a subsingleton even though the SQL result is a list. -/
theorem requestKey_filter_subsingleton_of_dbValid (db : RelationalDb)
    (hValid : DbValid db) (employeeId : Nat) (key : String) :
    ∀ r ∈ (db.requests.filter fun r =>
        r.employeeId == employeeId && r.requestKey == some key),
      ∀ s ∈ (db.requests.filter fun r =>
        r.employeeId == employeeId && r.requestKey == some key),
      r.id = s.id := by
  intro r hr s hs
  have hrMem := (List.mem_filter.mp hr).1
  have hsMem := (List.mem_filter.mp hs).1
  have hrPred := (List.mem_filter.mp hr).2
  have hsPred := (List.mem_filter.mp hs).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hrPred hsPred
  have hEmp : r.employeeId = s.employeeId := hrPred.1.trans hsPred.1.symm
  exact hValid.reqKeyUnique r hrMem s hsMem key hrPred.2 hsPred.2 hEmp

/-- Field-level ActiveRecord validations alone do not enforce the database
unique/PK constraints.  `ModelValidation` deliberately omits `DbValid`'s
uniqueness, foreign-key and fresh-id requirements. -/
structure ModelValidation (db : RelationalDb) : Prop where
  reqDaysPositive : ∀ r ∈ db.requests, 0 < r.requestedDays
  balanceInvariant : ∀ e ∈ db.employees, e.leaveUsed ≤ e.annualTotal

theorem dbValid_implies_modelValidation (db : RelationalDb) (hValid : DbValid db) :
    ModelValidation db where
  reqDaysPositive := hValid.reqDaysPositive
  balanceInvariant := hValid.balanceInvariant

/-- A database with duplicate primary keys but otherwise valid field-level
values: model validations pass, enforced DB constraints do not. -/
def duplicateKeyDb : RelationalDb where
  employees :=
    [{ id := 1
       role := Role.member ⟨"eng"⟩
       tenureMonths := 0
       annualTotal := 10
       leaveUsed := 0 }]
  requests :=
    [ { id := 1, employeeId := 1, requestedDays := 1, requestKey := some "dup"
        approvedById := none }
    , { id := 1, employeeId := 1, requestedDays := 1, requestKey := some "dup"
        approvedById := none } ]
  audits := []
  nextRequestId := 2
  nextAuditId := 1

theorem modelValidation_does_not_enforce_primary_key :
    ModelValidation duplicateKeyDb ∧ ¬ DbValid duplicateKeyDb := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro r hr
      simp [duplicateKeyDb] at hr
      rcases hr with rfl | rfl <;> decide
    · intro e he
      simp [duplicateKeyDb] at he
      subst he
      decide
  · intro hValid
    have hNotNodup : ¬ ([1, 1] : List Nat).Nodup := by decide
    exact hNotNodup (by simpa [duplicateKeyDb] using hValid.reqPkUnique)

/-- The admitted SELECT wire syntax.  Keys are encoded without `|`; the
controller rejects malformed keys before this boundary. -/
def encodeSelect : SelectQuery → String
  | .employeeById employeeId => "SELECT_EMPLOYEE|" ++ Nat.repr employeeId
  | .requestsFor employeeId => "SELECT_REQUESTS|" ++ Nat.repr employeeId
  | .requestByKey employeeId key =>
      "SELECT_REQUEST_KEY|" ++ Nat.repr employeeId ++ "|" ++ key
  | .nullKeyFor employeeId => "SELECT_NULL_KEYS|" ++ Nat.repr employeeId
  | .pendingFor employeeId => "SELECT_PENDING|" ++ Nat.repr employeeId
  | .approvedFor employeeId => "SELECT_APPROVED|" ++ Nat.repr employeeId
  | .joinEmployee employeeId => "SELECT_JOIN_EMPLOYEE|" ++ Nat.repr employeeId
  | .existsRequestByKey employeeId key =>
      "EXISTS_REQUEST_KEY|" ++ Nat.repr employeeId ++ "|" ++ key
  | .countRequestsFor employeeId => "COUNT_REQUESTS|" ++ Nat.repr employeeId

def parseSelect? (command : String) : Option SelectQuery :=
  match splitPipes command with
  | ["SELECT_EMPLOYEE", employeeId] =>
      (parseNat? employeeId).map SelectQuery.employeeById
  | ["SELECT_REQUESTS", employeeId] =>
      (parseNat? employeeId).map SelectQuery.requestsFor
  | ["SELECT_REQUEST_KEY", employeeId, key] =>
      (parseNat? employeeId).map fun id => SelectQuery.requestByKey id key
  | ["SELECT_NULL_KEYS", employeeId] =>
      (parseNat? employeeId).map SelectQuery.nullKeyFor
  | ["SELECT_PENDING", employeeId] =>
      (parseNat? employeeId).map SelectQuery.pendingFor
  | ["SELECT_APPROVED", employeeId] =>
      (parseNat? employeeId).map SelectQuery.approvedFor
  | ["SELECT_JOIN_EMPLOYEE", employeeId] =>
      (parseNat? employeeId).map SelectQuery.joinEmployee
  | ["EXISTS_REQUEST_KEY", employeeId, key] =>
      (parseNat? employeeId).map fun id => SelectQuery.existsRequestByKey id key
  | ["COUNT_REQUESTS", employeeId] =>
      (parseNat? employeeId).map SelectQuery.countRequestsFor
  | _ => none

/-- Concrete supported syntax round-trips; unsupported SQL is rejected. -/
theorem parseSelect_employee_supported :
    parseSelect? "SELECT_EMPLOYEE|10" = some (.employeeById 10) := by decide

theorem parseSelect_count_supported :
    parseSelect? "COUNT_REQUESTS|10" = some (.countRequestsFor 10) := by decide

theorem parseSelect_unsupported_rejected :
    parseSelect? "SELECT * FROM employees" = none := by decide

theorem parseSelect_unsupported_join_rejected :
    parseSelect? "SELECT employees.* FROM employees INNER JOIN leave_requests" = none := by
  decide

end Rails.RelationalSqlRefinement
