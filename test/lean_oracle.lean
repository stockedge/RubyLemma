import Lean
import LeanRuby
import Examples

/-!
Test oracle: evaluates every vector with native Lean, `evalCore` and `evalRuby`, fails if the three
disagree, and prints the agreed result as JSON for `test/differential_test.rb` to compare with real
Ruby.

* `lean_oracle`                    prints the fixed boundary vectors (this is what `lake test` runs).
* `lean_oracle --input <file>`     reads JSON vectors (same field names as the fixed ones, without the
  expected values) and prints the same JSON shape with the expected values filled in. The Ruby test
  uses this for seeded random vectors, so random inputs are compared with Lean as well.
-/

open Lean
open LeanRuby.CoreToRuby
open LeanRuby.Frontend

private def oracleFail (message : String) : IO α := throw <| IO.userError message

/-- A lowered program together with its Ruby-AST compilation, computed once. -/
private structure Compiled where
  prog : Prog
  rprog : RProgram

private structure Programs where
  paidLeave : Compiled
  payroll : Compiled
  authorization : Compiled
  listAndOption : Compiled
  shadowing : Compiled
  edgeCases : Compiled
  nameCollisions : Compiled
  neutralBusiness : Compiled
  recursion : Compiled
  nestedStructs : Compiled

private def loadPrograms : IO Programs := do
  let modules : List Name := [`Examples.PaidLeave, `Examples.Payroll, `Examples.Authorization,
    `Examples.ListAndOption, `Examples.Shadowing, `Examples.EdgeCases, `Examples.NameCollisions,
    `Examples.NeutralBusiness, `Examples.Recursion, `Examples.NestedStructs]
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun m => { module := m : Import }).toArray {}
  let ctx : Core.Context := { fileName := "<oracle>", fileMap := FileMap.ofString "" }
  let load (m : Name) : IO Compiled := do
    let ((prog, _), _) ← (transpileModules [m]).toIO ctx { env := env }
    return { prog, rprog := compileProg prog }
  return {
    paidLeave := ← load `Examples.PaidLeave
    payroll := ← load `Examples.Payroll
    authorization := ← load `Examples.Authorization
    listAndOption := ← load `Examples.ListAndOption
    shadowing := ← load `Examples.Shadowing
    edgeCases := ← load `Examples.EdgeCases
    nameCollisions := ← load `Examples.NameCollisions
    neutralBusiness := ← load `Examples.NeutralBusiness
    recursion := ← load `Examples.Recursion
    nestedStructs := ← load `Examples.NestedStructs }

private def leaveDecisionToJson : Examples.PaidLeave.LeaveDecision → Json
  | .approved rem => Json.mkObj [("tag", "approved"), ("remaining_after", toJson rem)]
  | .rejected rsn => Json.mkObj [("tag", "rejected"), ("reason", toJson rsn)]

private partial def valToJson : Val → Json
  | .nat n => toJson n
  | .int i => toJson i
  | .bool b => toJson b
  | .string s => toJson s
  | .unit => Json.null
  | .list xs => Json.arr (xs.map valToJson).toArray
  | .option none => Json.mkObj [("tag", "none")]
  | .option (some v) => Json.mkObj [("tag", "some"), ("value", valToJson v)]
  | .ctor _ cn fs =>
    if cn == "Examples.PaidLeave.LeaveDecision.approved" then
      match fs with
      | [rem] => Json.mkObj [("tag", "approved"), ("remaining_after", valToJson rem)]
      | _ => Json.null
    else if cn == "Examples.PaidLeave.LeaveDecision.rejected" then
      match fs with
      | [rsn] => Json.mkObj [("tag", "rejected"), ("reason", valToJson rsn)]
      | _ => Json.null
    else if cn == "Examples.Payroll.PaySlip.mk" then
      match fs with
      | [g, t, n] =>
        Json.mkObj [
          ("gross_pay", valToJson g),
          ("tax_amount", valToJson t),
          ("net_pay", valToJson n)
        ]
      | _ => Json.null
    else if cn == "Prod.mk" then
      match fs with
      | [a, b] => Json.mkObj [("fst", valToJson a), ("snd", valToJson b)]
      | _ => Json.null
    else if cn == "Examples.Recursion.Tree.leaf" then
      match fs with
      | [value] => Json.mkObj [("tag", "leaf"), ("value", valToJson value)]
      | _ => Json.null
    else if cn == "Examples.Recursion.Tree.node" then
      match fs with
      | [left, right] => Json.mkObj [("tag", "node"), ("left", valToJson left), ("right", valToJson right)]
      | _ => Json.null
    else if cn == "Examples.NestedStructs.Invoice.mk" then
      match fs with
      | [cents, tax] => Json.mkObj [("cents", valToJson cents), ("tax", valToJson tax)]
      | _ => Json.null
    else if cn == "Examples.NameCollisions.Span.mk" then
      match fs with
      | [e, ev, fb, f, h, i, th] => Json.mkObj [
          ("end", valToJson e), ("endVal", valToJson ev), ("fooBar", valToJson fb),
          ("foo_bar", valToJson f), ("hash", valToJson h), ("inspect", valToJson i), ("toH", valToJson th)]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedFields.mk" then
      match fs with
      | [a, b, c, d] => Json.arr #[valToJson a, valToJson b, valToJson c, valToJson d]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedVariant.values" then
      match fs with
      | [a, b, c, d] => Json.mkObj [("tag", "values"), ("fields", Json.arr #[valToJson a, valToJson b, valToJson c, valToJson d])]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedVariant.empty" then
      Json.mkObj [("tag", "empty")]
    else
      Json.mkObj [("ctor", cn), ("fields", Json.arr (fs.map valToJson).toArray)]

private partial def rvalToJson : RVal → Json
  | .int i => toJson i
  | .bool b => toJson b
  | .str s => toJson s
  | .nil => Json.null
  | .array xs => Json.arr (xs.map rvalToJson).toArray
  | .option none => Json.mkObj [("tag", "none")]
  | .option (some v) => Json.mkObj [("tag", "some"), ("value", rvalToJson v)]
  | .data _ cn fs =>
    if cn == "Examples.PaidLeave.LeaveDecision.approved" then
      match fs with
      | [rem] => Json.mkObj [("tag", "approved"), ("remaining_after", rvalToJson rem)]
      | _ => Json.null
    else if cn == "Examples.PaidLeave.LeaveDecision.rejected" then
      match fs with
      | [rsn] => Json.mkObj [("tag", "rejected"), ("reason", rvalToJson rsn)]
      | _ => Json.null
    else if cn == "Examples.Payroll.PaySlip.mk" then
      match fs with
      | [g, t, n] =>
        Json.mkObj [
          ("gross_pay", rvalToJson g),
          ("tax_amount", rvalToJson t),
          ("net_pay", rvalToJson n)
        ]
      | _ => Json.null
    else if cn == "Prod.mk" then
      match fs with
      | [a, b] => Json.mkObj [("fst", rvalToJson a), ("snd", rvalToJson b)]
      | _ => Json.null
    else if cn == "Examples.Recursion.Tree.leaf" then
      match fs with
      | [value] => Json.mkObj [("tag", "leaf"), ("value", rvalToJson value)]
      | _ => Json.null
    else if cn == "Examples.Recursion.Tree.node" then
      match fs with
      | [left, right] => Json.mkObj [("tag", "node"), ("left", rvalToJson left), ("right", rvalToJson right)]
      | _ => Json.null
    else if cn == "Examples.NestedStructs.Invoice.mk" then
      match fs with
      | [cents, tax] => Json.mkObj [("cents", rvalToJson cents), ("tax", rvalToJson tax)]
      | _ => Json.null
    else if cn == "Examples.NameCollisions.Span.mk" then
      match fs with
      | [e, ev, fb, f, h, i, th] => Json.mkObj [
          ("end", rvalToJson e), ("endVal", rvalToJson ev), ("fooBar", rvalToJson fb),
          ("foo_bar", rvalToJson f), ("hash", rvalToJson h), ("inspect", rvalToJson i), ("toH", rvalToJson th)]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedFields.mk" then
      match fs with
      | [a, b, c, d] => Json.arr #[rvalToJson a, rvalToJson b, rvalToJson c, rvalToJson d]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedVariant.values" then
      match fs with
      | [a, b, c, d] => Json.mkObj [("tag", "values"), ("fields", Json.arr #[rvalToJson a, rvalToJson b, rvalToJson c, rvalToJson d])]
      | _ => Json.null
    else if cn == "Examples.EdgeCases.NamedVariant.empty" then
      Json.mkObj [("tag", "empty")]
    else
      Json.mkObj [("ctor", cn), ("fields", Json.arr (fs.map rvalToJson).toArray)]


private def assertThreeWay (c : Compiled) (fn : String) (args : List Val)
    (nativeJson : Json) (fuel : Nat := 1000) : IO Json := do
  let some d := c.prog.findDecl? fn
    | oracleFail s!"oracle: unknown lowered function {fn}"
  let env ←
    match bindMany (d.params.map (·.name)) args [] with
    | .ok e => pure e
    | .error err => oracleFail s!"oracle bindMany {fn}: {err}"
  let coreVal ←
    match evalCore c.prog fuel env d.body with
    | .ok v => pure v
    | .error err => oracleFail s!"oracle evalCore {fn}: {err}"
  let rubyVal ←
    match evalRuby c.rprog fuel (compileEnv env) (compileExpr d.body) with
    | .ok rv => pure rv
    | .error err => oracleFail s!"oracle evalRuby {fn}: {err}"
  let coreJ := valToJson coreVal
  let rubyJ := rvalToJson rubyVal
  if coreJ.compress != rubyJ.compress then
    oracleFail s!"Core/RubySem mismatch on {fn}: core={coreJ.compress} ruby={rubyJ.compress}"
  if nativeJson.compress != coreJ.compress then
    oracleFail s!"Native/Core mismatch on {fn}: native={nativeJson.compress} core={coreJ.compress}"
  return nativeJson

/-! ## Value builders shared by the fixed vectors and the JSON input mode -/

private def ctorVal (typeName ctorShortName : String) (fields : List Val) : Val :=
  .ctor typeName s!"{typeName}.{ctorShortName}" fields

-- `DepartmentId` has one field, so the frontend collapses it to its `String`; the Core/Ruby sides
-- therefore receive a bare string where Lean has `⟨dept⟩`.
private def roleSpec (kind dept : String) : IO (Examples.Authorization.Role × Val) :=
  let ty := "Examples.Authorization.Role"
  match kind with
  | "admin" => pure (.admin, ctorVal ty "admin" [])
  | "manager" => pure (.manager ⟨dept⟩, ctorVal ty "manager" [.string dept])
  | "member" => pure (.member ⟨dept⟩, ctorVal ty "member" [.string dept])
  | _ => oracleFail s!"oracle input: unknown role kind {kind}"

private def actionSpec (kind : String) (amount : Nat) : IO (Examples.Authorization.Action × Val) :=
  let ty := "Examples.Authorization.Action"
  match kind with
  | "read" => pure (.read, ctorVal ty "read" [])
  | "approve" => pure (.approve amount, ctorVal ty "approve" [.nat amount])
  | "delete" => pure (.delete, ctorVal ty "delete" [])
  | _ => oracleFail s!"oracle input: unknown action kind {kind}"

private def leaveActionSpec (kind : String) : IO (Examples.Authorization.LeaveAction × Val) :=
  let ty := "Examples.Authorization.LeaveAction"
  match kind with
  | "view" => pure (.view, ctorVal ty "view" [])
  | "request" => pure (.request, ctorVal ty "request" [])
  | "approve" => pure (.approve, ctorVal ty "approve" [])
  | _ => oracleFail s!"oracle input: unknown leave action {kind}"

private def employmentTypeSpec (kind : String) (rate : Nat) : IO (Examples.Payroll.EmploymentType × Val) :=
  let ty := "Examples.Payroll.EmploymentType"
  match kind with
  | "full_time" => pure (.fullTime, ctorVal ty "fullTime" [])
  | "part_time" => pure (.partTime rate, ctorVal ty "partTime" [.nat rate])
  | "contractor" => pure (.contractor rate, ctorVal ty "contractor" [.nat rate])
  | _ => oracleFail s!"oracle input: unknown employment kind {kind}"

/-! ## One builder per vector shape: runs the three-way check and returns the JSON case -/

private def paidLeaveCase (ps : Programs) (tot used req ten maxCarry minTen : Nat)
    (allowNeg : Bool) : IO Json := do
  let pol : Examples.PaidLeave.LeavePolicy :=
    { maxCarryover := maxCarry, minTenureMonths := minTen, allowNegative := allowNeg }
  let polVal := ctorVal "Examples.PaidLeave.LeavePolicy" "mk"
    [.nat maxCarry, .nat minTen, .bool allowNeg]
  let natRem := Examples.PaidLeave.remainingLeave tot used
  let _ ← assertThreeWay ps.paidLeave "Examples.PaidLeave.remainingLeave" [.nat tot, .nat used] (toJson natRem)
  let natCarry := Examples.PaidLeave.carryoverDays tot pol
  let _ ← assertThreeWay ps.paidLeave "Examples.PaidLeave.carryoverDays" [.nat tot, polVal] (toJson natCarry)
  let natDec := Examples.PaidLeave.evaluateLeaveRequest tot used req ten pol
  let decJ ← assertThreeWay ps.paidLeave "Examples.PaidLeave.evaluateLeaveRequest"
    [.nat tot, .nat used, .nat req, .nat ten, polVal] (leaveDecisionToJson natDec)
  return Json.mkObj [
    ("total", toJson tot), ("used", toJson used), ("requested", toJson req), ("tenure", toJson ten),
    ("max_carryover", toJson maxCarry), ("min_tenure_months", toJson minTen),
    ("allow_negative", toJson allowNeg),
    ("remaining", toJson natRem), ("carryover", toJson natCarry), ("decision", decJ)]

private def payrollCase (ps : Programs) (empKind : String) (empRate base hours overtimeRate
    taxPercent deduction : Nat) : IO Json := do
  let (empType, empTypeVal) ← employmentTypeSpec empKind empRate
  let inp : Examples.Payroll.PayrollInput :=
    { empType, baseMonthly := base, overtimeHours := hours, overtimeRate, taxPercent, deduction }
  let inpVal := ctorVal "Examples.Payroll.PayrollInput" "mk"
    [empTypeVal, .nat base, .nat hours, .nat overtimeRate, .nat taxPercent, .nat deduction]
  let slip := Examples.Payroll.calculatePaySlip inp
  let slipJ := Json.mkObj [
    ("gross_pay", toJson slip.grossPay), ("tax_amount", toJson slip.taxAmount),
    ("net_pay", toJson slip.netPay)]
  let _ ← assertThreeWay ps.payroll "Examples.Payroll.calculatePaySlip" [inpVal] slipJ
  let gross ← assertThreeWay ps.payroll "Examples.Payroll.grossSalary" [inpVal]
    (toJson (Examples.Payroll.grossSalary inp))
  let overtime ← assertThreeWay ps.payroll "Examples.Payroll.overtimePay" [.nat hours, .nat overtimeRate]
    (toJson (Examples.Payroll.overtimePay hours overtimeRate))
  return Json.mkObj [
    ("emp_kind", toJson empKind), ("emp_rate", toJson empRate), ("base", toJson base),
    ("overtime_hours", toJson hours), ("overtime_rate", toJson overtimeRate),
    ("tax_percent", toJson taxPercent), ("deduction", toJson deduction), ("slip", slipJ),
    ("gross_salary", gross), ("overtime_pay", overtime)]

private def authorizationCase (ps : Programs) (roleKind roleDept actionKind : String)
    (actionAmount : Nat) (resDept : String) (resArchived : Bool) (resLimit : Nat) : IO Json := do
  let (role, roleVal) ← roleSpec roleKind roleDept
  let (action, actionVal) ← actionSpec actionKind actionAmount
  let res : Examples.Authorization.Resource :=
    { department := ⟨resDept⟩, archived := resArchived, approvalLimit := resLimit }
  let resVal := ctorVal "Examples.Authorization.Resource" "mk"
    [.string resDept, .bool resArchived, .nat resLimit]
  let ok := Examples.Authorization.authorize role action res
  let _ ← assertThreeWay ps.authorization "Examples.Authorization.authorize" [roleVal, actionVal, resVal] (toJson ok)
  return Json.mkObj [
    ("role_kind", toJson roleKind), ("role_dept", toJson roleDept),
    ("action_kind", toJson actionKind), ("action_amount", toJson actionAmount),
    ("res_dept", toJson resDept), ("res_archived", toJson resArchived),
    ("res_limit", toJson resLimit), ("allowed", toJson ok)]

private def leaveAuthorizationCase (ps : Programs) (actorId : Nat) (actorKind actorDept : String)
    (actionKind : String) (ownerId : Nat) (ownerKind ownerDept : String) : IO Json := do
  let (actorRole, actorRoleVal) ← roleSpec actorKind actorDept
  let (ownerRole, ownerRoleVal) ← roleSpec ownerKind ownerDept
  let (action, actionVal) ← leaveActionSpec actionKind
  let partyTy := "Examples.Authorization.LeaveParty"
  let ok := Examples.Authorization.authorizeLeave ⟨actorId, actorRole⟩ action ⟨ownerId, ownerRole⟩
  let _ ← assertThreeWay ps.authorization "Examples.Authorization.authorizeLeave"
    [ctorVal partyTy "mk" [.nat actorId, actorRoleVal], actionVal,
     ctorVal partyTy "mk" [.nat ownerId, ownerRoleVal]] (toJson ok)
  return Json.mkObj [
    ("actor_id", toJson actorId), ("actor_role_kind", toJson actorKind),
    ("actor_role_dept", toJson actorDept), ("action", toJson actionKind),
    ("owner_id", toJson ownerId), ("owner_role_kind", toJson ownerKind),
    ("owner_role_dept", toJson ownerDept), ("allowed", toJson ok)]

private def supervisesCase (ps : Programs) (supervisorKind supervisorDept subordinateKind
    subordinateDept : String) : IO Json := do
  let (supervisor, supervisorVal) ← roleSpec supervisorKind supervisorDept
  let (subordinate, subordinateVal) ← roleSpec subordinateKind subordinateDept
  let ok := Examples.Authorization.supervises supervisor subordinate
  let _ ← assertThreeWay ps.authorization "Examples.Authorization.supervises"
    [supervisorVal, subordinateVal] (toJson ok)
  return Json.mkObj [
    ("supervisor_kind", toJson supervisorKind), ("supervisor_dept", toJson supervisorDept),
    ("subordinate_kind", toJson subordinateKind), ("subordinate_dept", toJson subordinateDept),
    ("allowed", toJson ok)]

private def natListCase (ps : Programs) (xs : List Nat) : IO Json := do
  let xsVal : Val := .list (xs.map .nat)
  let s := Examples.ListAndOption.sumList xs
  let inc := Examples.ListAndOption.incrementAll xs
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.sumList" [xsVal] (toJson s)
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.incrementAll" [xsVal] (toJson inc)
  return Json.mkObj [("kind", "nat_list"), ("xs", toJson xs), ("sum", toJson s), ("inc", toJson inc)]

private def intFilterCase (ps : Programs) (xs : List Int) : IO Json := do
  let fp := Examples.ListAndOption.filterPositive xs
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.filterPositive" [.list (xs.map .int)] (toJson fp)
  return Json.mkObj [("kind", "int_filter"), ("xs", toJson xs), ("filtered", toJson fp)]

private def intDivModCase (ps : Programs) (a b : Int) : IO Json := do
  let res := Examples.ListAndOption.intDivModSum a b
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.intDivModSum" [.int a, .int b] (toJson res)
  return Json.mkObj [("kind", "int_divmod"), ("a", toJson a), ("b", toJson b), ("result", toJson res)]

private def natDivModCase (ps : Programs) (a b : Nat) : IO Json := do
  let res := Examples.ListAndOption.natDivModSum a b
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.natDivModSum" [.nat a, .nat b] (toJson res)
  return Json.mkObj [("kind", "nat_divmod"), ("a", toJson a), ("b", toJson b), ("result", toJson res)]

private def natShiftRightCase (ps : Programs) (a b : Nat) : IO Json := do
  let res := Examples.ListAndOption.natShiftRight a b
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.natShiftRight" [.nat a, .nat b] (toJson res)
  return Json.mkObj [("kind", "nat_shr"), ("a", toJson a), ("b", toJson b), ("result", toJson res)]

private def optionAddCase (ps : Programs) (ox : Option Nat) (y : Nat) : IO Json := do
  let res := Examples.ListAndOption.optionAdd ox y
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.optionAdd" [.option (ox.map .nat), .nat y] (toJson res)
  return Json.mkObj [
    ("kind", "opt_add"), ("opt", match ox with | none => Json.null | some v => toJson v),
    ("y", toJson y), ("result", toJson res)]

private def safeDivideOptCase (ps : Programs) (a b : Nat) : IO Json := do
  let resJ := match Examples.ListAndOption.safeDivideOpt a b with
    | none => Json.mkObj [("tag", "none")]
    | some v => Json.mkObj [("tag", "some"), ("value", toJson v)]
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.safeDivideOpt" [.nat a, .nat b] resJ
  return Json.mkObj [("kind", "safe_div_opt"), ("a", toJson a), ("b", toJson b), ("result", resJ)]

private def greetCase (ps : Programs) (name : String) (isVip : Bool) : IO Json := do
  let res := Examples.ListAndOption.greetUser name isVip
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.greetUser" [.string name, .bool isVip] (toJson res)
  return Json.mkObj [("kind", "greet"), ("name", toJson name), ("vip", toJson isVip), ("result", toJson res)]

private def stringSizeCase (ps : Programs) (s : String) : IO Json := do
  let len := Examples.ListAndOption.stringLength s
  let bytes := Examples.ListAndOption.stringByteSize s
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.stringLength" [.string s] (toJson len)
  let _ ← assertThreeWay ps.listAndOption "Examples.ListAndOption.stringByteSize" [.string s] (toJson bytes)
  return Json.mkObj [("kind", "string_size"), ("s", toJson s), ("length", toJson len), ("utf8_byte_size", toJson bytes)]

private def shadowingCase (ps : Programs) (a b : Nat) : IO Json := do
  let res := Examples.Shadowing.shadow a b
  let _ ← assertThreeWay ps.shadowing "Examples.Shadowing.shadow" [.nat a, .nat b] (toJson res)
  return Json.mkObj [("a", toJson a), ("b", toJson b), ("result", toJson res)]

private def orderVal (units unitPrice discount : Nat) : Val :=
  ctorVal "Examples.NeutralBusiness.Order" "mk" [.nat units, .nat unitPrice, .nat discount]

private def neutralBusinessCase (ps : Programs) (units unitPrice discount : Nat) : IO Json := do
  let order : Examples.NeutralBusiness.Order := { units, unitPrice, discount }
  let ov := orderVal units unitPrice discount
  let gross ← assertThreeWay ps.neutralBusiness "Examples.NeutralBusiness.gross" [ov]
    (toJson (Examples.NeutralBusiness.gross order))
  let specTotal ← assertThreeWay ps.neutralBusiness "Examples.NeutralBusiness.specTotal" [ov]
    (toJson (Examples.NeutralBusiness.specTotal order))
  let implTotal ← assertThreeWay ps.neutralBusiness "Examples.NeutralBusiness.implTotal" [ov]
    (toJson (Examples.NeutralBusiness.implTotal order))
  return Json.mkObj [
    ("units", toJson units), ("unit_price", toJson unitPrice), ("discount", toJson discount),
    ("gross", gross), ("spec_total", specTotal), ("impl_total", implTotal)]

private def arithCase (ps : Programs) (n : Nat) (i : Int) : IO Json := do
  let res ← assertThreeWay ps.edgeCases "Examples.EdgeCases.arithShowcase" [.nat n, .int i]
    (toJson (Examples.EdgeCases.arithShowcase n i))
  return Json.mkObj [("kind", "arith"), ("n", toJson n), ("i", toJson i), ("result", res)]

private def sumListTrCase (ps : Programs) (xs : List Nat) (acc : Nat) : IO Json := do
  let res ← assertThreeWay ps.edgeCases "Examples.EdgeCases.sumListTR" [.list (xs.map .nat), .nat acc]
    (toJson (Examples.EdgeCases.sumListTR xs acc))
  return Json.mkObj [("kind", "sum_list_tr"), ("xs", toJson xs), ("acc", toJson acc), ("result", res)]

private def formatIntCase (ps : Programs) (i : Int) : IO Json := do
  let res ← assertThreeWay ps.edgeCases "Examples.EdgeCases.formatInt" [.int i]
    (toJson (Examples.EdgeCases.formatInt i))
  return Json.mkObj [("kind", "format_int"), ("i", toJson i), ("result", res)]

/-- `a ^ b` and `a <<< b` in the range where the runtime limit (`MAX_NAT_BITS`) does not apply. -/
private def natPowShiftLeftCase (ps : Programs) (a b : Nat) : IO Json := do
  let pow ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.bigPow" [.nat a, .nat b]
    (toJson (Examples.NameCollisions.bigPow a b))
  let shl ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.bigShl" [.nat a, .nat b]
    (toJson (Examples.NameCollisions.bigShl a b))
  return Json.mkObj [("kind", "nat_pow_shl"), ("a", toJson a), ("b", toJson b), ("pow", pow), ("shl", shl)]

private def nameCollisionPublicCase (ps : Programs) (n a b : Nat) (h : String) (items : List Nat) : IO Json := do
  let span : Examples.NameCollisions.Span :=
    { «end» := n, endVal := a, fooBar := 1, foo_bar := 2, hash := h, inspect := b, toH := 4 }
  let spanVal := ctorVal "Examples.NameCollisions.Span" "mk"
    [.nat n, .nat a, .nat 1, .nat 2, .string h, .nat b, .nat 4]
  let spanTotal ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.spanTotal" [spanVal]
    (toJson (Examples.NameCollisions.spanTotal span))
  let spanHash ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.spanHash" [spanVal]
    (toJson (Examples.NameCollisions.spanHash span))
  let made := Examples.NameCollisions.mkSpan n a h
  let madeJson := Json.mkObj [("end", toJson made.«end»), ("endVal", toJson made.endVal),
    ("fooBar", toJson made.fooBar), ("foo_bar", toJson made.foo_bar), ("hash", toJson made.hash),
    ("inspect", toJson made.inspect), ("toH", toJson made.toH)]
  let _ ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.mkSpan" [.nat n, .nat a, .string h] madeJson
  let mut wrappers := []
  for (name, declName, value) in [
      ("method", "method", Examples.NameCollisions.method n), ("format", "format", Examples.NameCollisions.format n),
      ("select", "select", Examples.NameCollisions.select n), ("puts", "puts", Examples.NameCollisions.puts n),
      ("private", "private", Examples.NameCollisions.«private» n), ("include", "include", Examples.NameCollisions.«include» n),
      ("test", "test", Examples.NameCollisions.test n), ("initialize", "initialize", Examples.NameCollisions.«initialize» n),
      ("then", "then'", Examples.NameCollisions.then' n), ("tap", "tap", Examples.NameCollisions.tap n),
      ("define_method", "define_method", Examples.NameCollisions.define_method n),
      ("instance_variable_get", "instance_variable_get", Examples.NameCollisions.instance_variable_get n)] do
    let result ← assertThreeWay ps.nameCollisions s!"Examples.NameCollisions.{declName}" [.nat n] (toJson value)
    wrappers := wrappers ++ [(name, result)]
  let bump ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.bump" [.list (items.map Val.nat)]
    (toJson (Examples.NameCollisions.bump items))
  let keepEven ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.keepEven" [.list (items.map Val.nat)]
    (toJson (Examples.NameCollisions.keepEven items))
  let countUp ← assertThreeWay ps.nameCollisions "Examples.NameCollisions.countUp" [.nat n]
    (toJson (Examples.NameCollisions.countUp n))
  return Json.mkObj [("kind", "public"), ("n", toJson n), ("a", toJson a), ("b", toJson b),
    ("hash", toJson h), ("items", toJson items), ("span_total", spanTotal), ("span_hash", spanHash),
    ("made", madeJson), ("wrappers", Json.mkObj wrappers), ("bump", bump), ("keep_even", keepEven), ("count_up", countUp)]

/-! ## Fixed boundary vectors -/

/-- `x - 1`, `x`, `x + 1` (without `x - 1` when `x = 0`): the values that decide a `<`/`≤` threshold. -/
private def around (x : Nat) : List Nat := (if x == 0 then [] else [x - 1]) ++ [x, x + 1]

private def withoutDuplicates (xs : List Nat) : List Nat := xs.eraseDups

private def codepointString (codepoints : List Nat) : String := String.ofList (codepoints.map Char.ofNat)

private def roleSpecs : List (String × String) :=
  [("admin", ""), ("manager", "hr"), ("manager", "eng"), ("member", "hr"), ("member", "eng"),
   ("manager", "HR"), ("member", " hr ")]

/-- UTF-8 width boundaries (1/2/3/4 bytes), combining marks, ZWJ sequences, regional indicators. -/
private def unicodeStrings : List String :=
  ["", "a", "alice", "日本語", "x\n", "\u0000"]
  ++ ([0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF].map fun cp => codepointString [cp])
  ++ [codepointString [0x65, 0x301], codepointString [0xE9], codepointString [0x61, 0x300, 0x301],
      codepointString [0x1F600], codepointString [0x1F468, 0x200D, 0x1F469, 0x200D, 0x1F467],
      codepointString [0x1F1EF, 0x1F1F5]]

private def fixedPaidLeaveCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for (maxCarry, minTen, allowNeg) in [(5, 6, false), (5, 6, true), (0, 0, true), (0, 0, false)] do
    for total in withoutDuplicates ([0, 20] ++ around maxCarry) do
      for used in withoutDuplicates [0, total / 2, total, total + 1] do
        let remaining := total - used
        for tenure in withoutDuplicates (around minTen ++ [100]) do
          for requested in withoutDuplicates [0, remaining - 1, remaining, remaining + 1] do
            cases := cases.push (← paidLeaveCase ps total used requested tenure maxCarry minTen allowNeg)
  return cases

private def fixedPayrollCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for (empKind, empRate) in [("full_time", 0), ("part_time", 2500), ("contractor", 35000)] do
    for (base, hours, overtimeRate) in [(300000, 10, 3000), (100000, 0, 0), (50000, 5, 2000), (0, 0, 0), (999, 3, 7)] do
      for taxPercent in [0, 1, 15, 50, 99, 100, 101, 1000] do
        let (empType, _) ← employmentTypeSpec empKind empRate
        let gross := Examples.Payroll.grossSalary
          { empType, baseMonthly := base, overtimeHours := hours, overtimeRate, taxPercent := 0, deduction := 0 }
        let afterTax := gross - gross * (Nat.min taxPercent 100) / 100
        for deduction in withoutDuplicates ([0, afterTax + 1000] ++ around afterTax) do
          cases := cases.push (← payrollCase ps empKind empRate base hours overtimeRate taxPercent deduction)
  return cases

private def fixedAuthorizationCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for (roleKind, roleDept) in roleSpecs do
    for (resDept, resArchived, resLimit) in
        [("hr", false, 1000), ("hr", true, 1000), ("eng", false, 10000), ("hr", false, 0),
         ("HR", false, 1000), (" hr", false, 1000)] do
      let actions := [("read", 0), ("delete", 0)]
        ++ (withoutDuplicates (0 :: around resLimit)).map fun amount => ("approve", amount)
      for (actionKind, amount) in actions do
        cases := cases.push (← authorizationCase ps roleKind roleDept actionKind amount resDept resArchived resLimit)
  return cases

private def fixedLeaveAuthorizationCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for actorId in [7, 8] do
    for (actorKind, actorDept) in roleSpecs do
      for action in ["view", "request", "approve"] do
        for ownerId in [7, 8] do
          for (ownerKind, ownerDept) in roleSpecs do
            cases := cases.push (← leaveAuthorizationCase ps actorId actorKind actorDept action ownerId ownerKind ownerDept)
  return cases

private def fixedSupervisesCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for (supervisorKind, supervisorDept) in roleSpecs do
    for (subordinateKind, subordinateDept) in roleSpecs do
      cases := cases.push (← supervisesCase ps supervisorKind supervisorDept subordinateKind subordinateDept)
  return cases

private def fixedListAndOptionCases (ps : Programs) : IO (Array Json) := do
  let mut cases := #[]
  for xs in [[], [0], [1, 2, 3, 4], [10, 0, 25, 3], [10 ^ 30, 1]] do
    cases := cases.push (← natListCase ps xs)
  for xs in [[], [-5, 0, 1, -2, 7, 3]] do
    cases := cases.push (← intFilterCase ps xs)
  -- Signs crossed with |a| < |b|, |a| = |b|, |a| > |b|, zero divisors and values beyond 64 bits.
  let intDividends : List Int := [0, 1, -1, 3, -3, 7, -7, 10 ^ 30 + 1, -(10 ^ 30 + 1)]
  let intDivisors : List Int := [0, 1, -1, 3, -3, 7, -7, 10 ^ 15, -(10 ^ 15), 10 ^ 30, -(10 ^ 30)]
  for a in intDividends do
    for b in intDivisors do
      cases := cases.push (← intDivModCase ps a b)
  -- `Nat` division by zero (b = 0), a < b, a = b, a > b and 10^30 / 7.
  let natOperands : List Nat := [0, 1, 6, 7, 8, 10 ^ 30]
  for a in natOperands do
    for b in natOperands do
      cases := cases.push (← natDivModCase ps a b)
      cases := cases.push (← safeDivideOptCase ps a b)
  for a in [0, 1, 255, 10 ^ 30] do
    for b in [0, 1, 8, 64, 70, 100] do
      cases := cases.push (← natShiftRightCase ps a b)
  for (ox, y) in [(none, 5), (some 0, 5), (some 10, 7), (some (10 ^ 30), 1)] do
    cases := cases.push (← optionAddCase ps ox y)
  for name in unicodeStrings do
    for isVip in [true, false] do
      cases := cases.push (← greetCase ps name isVip)
    cases := cases.push (← stringSizeCase ps name)
  return cases

private def fixedEdgeCases (ps : Programs) : IO (Array Json) := do
  let mut cases : Array Json := #[]
  let lit (n : Nat) : Val := ctorVal "Examples.EdgeCases.ExprTree" "lit" [.nat n]
  let add (l r : Val) : Val := ctorVal "Examples.EdgeCases.ExprTree" "add" [l, r]
  let evalTree (t : Examples.EdgeCases.ExprTree) (v : Val) : IO Json :=
    assertThreeWay ps.edgeCases "Examples.EdgeCases.evalExprTree" [v] (toJson (Examples.EdgeCases.evalExprTree t))
  let e1 ← evalTree (.lit 7) (lit 7)
  let e2 ← evalTree (.add (.lit 3) (.add (.lit 10) (.lit 4))) (add (lit 3) (add (lit 10) (lit 4)))
  cases := cases.push <| Json.mkObj [("kind", "expr_tree"), ("e1", e1), ("e2", e2)]

  let tokenTy := "Examples.EdgeCases.Token"
  let tc1 ← assertThreeWay ps.edgeCases "Examples.EdgeCases.tokenCode" [ctorVal tokenTy "eof" []]
    (toJson (Examples.EdgeCases.tokenCode .eof))
  let tc2 ← assertThreeWay ps.edgeCases "Examples.EdgeCases.tokenCode" [ctorVal tokenTy "token" [.nat 42]]
    (toJson (Examples.EdgeCases.tokenCode (.token 42)))
  cases := cases.push <| Json.mkObj [("kind", "token"), ("eof", tc1), ("tok42", tc2)]

  let colorTy := "Examples.EdgeCases.Color"
  let sc1 ← assertThreeWay ps.edgeCases "Examples.EdgeCases.sameColor"
    [ctorVal colorTy "red" [], ctorVal colorTy "red" []] (toJson (Examples.EdgeCases.sameColor .red .red))
  let sc2 ← assertThreeWay ps.edgeCases "Examples.EdgeCases.sameColor"
    [ctorVal colorTy "red" [], ctorVal colorTy "blue" []] (toJson (Examples.EdgeCases.sameColor .red .blue))
  cases := cases.push <| Json.mkObj [("kind", "color"), ("same", sc1), ("diff", sc2)]

  let pm : Examples.EdgeCases.PropMid := { a := 3, h := by omega, b := 9 }
  let pmRes ← assertThreeWay ps.edgeCases "Examples.EdgeCases.getPropMidB"
    [ctorVal "Examples.EdgeCases.PropMid" "mk" [.nat 3, .nat 9]] (toJson (Examples.EdgeCases.getPropMidB pm))
  cases := cases.push <| Json.mkObj [("kind", "prop_mid"), ("a", toJson 3), ("b", toJson 9), ("result", pmRes)]

  let vRes ← assertThreeWay ps.edgeCases "Examples.EdgeCases.vecSum"
    [ctorVal "Examples.EdgeCases.Vec2" "mk" [.nat 10, .nat 25]]
    (toJson (Examples.EdgeCases.vecSum { x₁ := 10, x₂ := 25 }))
  cases := cases.push <| Json.mkObj [("kind", "vec2"), ("x1", toJson 10), ("x2", toJson 25), ("result", vRes)]

  let dRes ← assertThreeWay ps.edgeCases "Examples.EdgeCases.sumData"
    [ctorVal "Examples.EdgeCases.Data" "mk" [.nat 11, .nat 22]]
    (toJson (Examples.EdgeCases.sumData { left := 11, right := 22 }))
  cases := cases.push <| Json.mkObj [("kind", "data"), ("left", toJson 11), ("right", toJson 22), ("result", dRes)]

  let nsRes ← assertThreeWay ps.edgeCases "Examples.EdgeCases.totalNsItems"
    [ctorVal "Examples.EdgeCases.NsA.Item" "mk" [.nat 3, .nat 100],
     ctorVal "Examples.EdgeCases.NsB.Item" "mk" [.nat 50, .string "box"]]
    (toJson (Examples.EdgeCases.totalNsItems { qty := 3, price := 100 } { weight := 50, tag := "box" }))
  cases := cases.push <| Json.mkObj [("kind", "ns_items"), ("result", nsRes)]

  let namedFields := ctorVal "Examples.EdgeCases.NamedFields" "mk"
    [.nat 7, .string "label", .bool true, .int (-11)]
  let namedFieldsResult ← assertThreeWay ps.edgeCases "Examples.EdgeCases.incrementNamedFields" [namedFields]
    (Json.arr #[toJson (8 : Nat), toJson "label", toJson true, toJson (-11 : Int)])
  cases := cases.push <| Json.mkObj [("kind", "named_fields"), ("result", namedFieldsResult)]

  let namedVariant := ctorVal "Examples.EdgeCases.NamedVariant" "values"
    [.nat 7, .string "label", .bool true, .int (-11)]
  let namedVariantResult ← assertThreeWay ps.edgeCases "Examples.EdgeCases.incrementNamedVariant" [namedVariant]
    (Json.mkObj [("tag", "values"), ("fields", Json.arr #[toJson (8 : Nat), toJson "label", toJson true, toJson (-11 : Int)])])
  cases := cases.push <| Json.mkObj [("kind", "named_variant"), ("result", namedVariantResult)]

  for (n, i) in [(12, (-5 : Int)), (7, 4), (0, 0), (10 ^ 30, -(10 ^ 25 : Int))] do
    cases := cases.push (← arithCase ps n i)

  for (a, b) in [(true, false), (false, true), (false, false)] do
    let res ← assertThreeWay ps.edgeCases "Examples.EdgeCases.miOr" [.bool a, .bool b]
      (toJson (Examples.EdgeCases.miOr a b))
    cases := cases.push <| Json.mkObj [("kind", "mi_or"), ("a", toJson a), ("b", toJson b), ("result", res)]

  let spJ ← assertThreeWay ps.edgeCases "Examples.EdgeCases.swapPair"
    [.ctor "Prod" "Prod.mk" [.nat 10, .string "hi"]]
    (let sp := Examples.EdgeCases.swapPair (10, "hi"); Json.mkObj [("fst", toJson sp.1), ("snd", toJson sp.2)])
  cases := cases.push <| Json.mkObj [("kind", "swap_pair"), ("fst", toJson 10), ("snd", "hi"), ("result", spJ)]

  cases := cases.push (← sumListTrCase ps [1, 2, 3, 4] 10)
  for i in [(0 : Int), 1, -1, 42, -42, 10 ^ 30, -(10 ^ 30)] do
    cases := cases.push (← formatIntCase ps i)
  return cases

private def recursionParityCase (ps : Programs) (n : Nat) : IO Json := do
  let even := Examples.Recursion.isEven n
  let odd := Examples.Recursion.isOdd n
  let fuel := n * 32 + 1000
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.isEven" [.nat n] (toJson even) fuel
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.isOdd" [.nat n] (toJson odd) fuel
  return Json.mkObj [("kind", "parity"), ("n", toJson n), ("even", toJson even), ("odd", toJson odd)]

private def recursionSumListCase (ps : Programs) (xs : List Nat) : IO Json := do
  let sum := Examples.Recursion.sumList xs
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.sumList" [.list (xs.map Val.nat)] (toJson sum)
  return Json.mkObj [("kind", "sum_list"), ("xs", toJson xs), ("sum", toJson sum)]

private def recursionOptLoopCase (ps : Programs) (n : Nat) (start : Option Nat) : IO Json := do
  let result := Examples.Recursion.optLoop n start
  let resultJson := match result with
    | none => Json.mkObj [("tag", "none")]
    | some value => Json.mkObj [("tag", "some"), ("value", toJson value)]
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.optLoop"
    [.nat n, .option (start.map Val.nat)] resultJson (n * 32 + 1000)
  return Json.mkObj [("kind", "option_loop"), ("n", toJson n),
    ("start", match start with | none => Json.null | some value => toJson value), ("result", resultJson)]

private def recursionRevOntoCase (ps : Programs) (xs acc : List Nat) : IO Json := do
  let result := Examples.Recursion.revOnto xs acc
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.revOnto"
    [.list (xs.map Val.nat), .list (acc.map Val.nat)] (toJson result) (xs.length * 32 + 1000)
  return Json.mkObj [("kind", "rev_onto"), ("xs", toJson xs), ("acc", toJson acc), ("result", toJson result)]

private def recursionCollectPrefixesCase (ps : Programs) (xs acc : List Nat) (seen : List (List Nat)) : IO Json := do
  let result := Examples.Recursion.collectPrefixes xs acc seen
  let args := [.list (xs.map Val.nat), .list (acc.map Val.nat),
    .list (seen.map fun row => .list (row.map Val.nat))]
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.collectPrefixes" args
    (toJson result) (xs.length * 32 + 1000)
  return Json.mkObj [("kind", "collect_prefixes"), ("xs", toJson xs), ("acc", toJson acc),
    ("seen", toJson seen), ("result", toJson result)]

private def recursionZigzagCase (ps : Programs) (xs a b : List Nat) : IO Json := do
  let result := Examples.Recursion.zigzag xs a b
  let resultJson := Json.mkObj [("fst", toJson result.1), ("snd", toJson result.2)]
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.zigzag"
    [.list (xs.map Val.nat), .list (a.map Val.nat), .list (b.map Val.nat)] resultJson (xs.length * 32 + 1000)
  return Json.mkObj [("kind", "zigzag"), ("xs", toJson xs), ("a", toJson a), ("b", toJson b), ("result", resultJson)]

private partial def recursionTreeJson : Examples.Recursion.Tree → Json
  | .leaf value => Json.mkObj [("tag", "leaf"), ("value", toJson value)]
  | .node left right => Json.mkObj [("tag", "node"), ("left", recursionTreeJson left), ("right", recursionTreeJson right)]

private def recursionTreeVal : Examples.Recursion.Tree → Val
  | .leaf value => .ctor "Examples.Recursion.Tree" "Examples.Recursion.Tree.leaf" [.nat value]
  | .node left right => .ctor "Examples.Recursion.Tree" "Examples.Recursion.Tree.node"
      [recursionTreeVal left, recursionTreeVal right]
termination_by tree => sizeOf tree

private def recursionField [FromJson α] (j : Json) (key : String) : IO α :=
  match j.getObjValAs? α key with
  | .ok value => pure value
  | .error error => oracleFail s!"oracle input: field '{key}': {error}"

private partial def parseRecursionTree (j : Json) : IO Examples.Recursion.Tree := do
  match (← recursionField j "tag" : String) with
  | "leaf" => pure (.leaf (← recursionField j "value"))
  | "node" => pure (.node (← parseRecursionTree (← recursionField j "left"))
      (← parseRecursionTree (← recursionField j "right")))
  | tag => oracleFail s!"oracle input: unknown recursion tree tag {tag}"

private def recursionTreeCase (ps : Programs) (depth : Nat) (tree : Examples.Recursion.Tree) : IO Json := do
  let treeVal := recursionTreeVal tree
  let sum := Examples.Recursion.treeSum tree
  let methodSum := Examples.Recursion.Tree.sum tree
  let extended := Examples.Recursion.leftSpine depth tree
  let fuel := (depth + 20) * 64 + 1000
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.treeSum" [treeVal] (toJson sum) fuel
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.Tree.sum" [treeVal] (toJson methodSum) fuel
  let extendedJson := recursionTreeJson extended
  let _ ← assertThreeWay ps.recursion "Examples.Recursion.leftSpine" [.nat depth, treeVal] extendedJson fuel
  return Json.mkObj [("kind", "tree"), ("depth", toJson depth), ("tree", recursionTreeJson tree),
    ("sum", toJson sum), ("method_sum", toJson methodSum), ("extended", extendedJson)]

private def fixedVectors (ps : Programs) : IO Json := do
  let mut shadowCases := #[]
  for (a, b) in [(5, 2), (0, 0), (10, 7)] do
    shadowCases := shadowCases.push (← shadowingCase ps a b)
  -- Small exponents/shifts: the limit in `LeanRuntime.nat_pow`/`nat_shl` is tested in Ruby only.
  let mut nameCollisionCases := #[]
  for a in [0, 1, 2, 7, 10 ^ 20] do
    for b in [0, 1, 3, 10, 64] do
      nameCollisionCases := nameCollisionCases.push (← natPowShiftLeftCase ps a b)
  let mut neutralCases := #[]
  for (units, unitPrice, discount) in
      [(0, 0, 0), (1, 0, 0), (0, 1, 5), (2, 5, 0), (2, 5, 10), (2, 5, 11), (3, 4, 5), (10, 3, 1)] do
    neutralCases := neutralCases.push (← neutralBusinessCase ps units unitPrice discount)
  let mut recursionCases := #[]
  for n in [0, 1, 2, 17, 100] do
    recursionCases := recursionCases.push (← recursionParityCase ps n)
  for xs in [[], [0], [1, 2, 3], [9, 0, 4, 2]] do
    recursionCases := recursionCases.push (← recursionSumListCase ps xs)
  recursionCases := recursionCases.push (← recursionOptLoopCase ps 0 none)
  recursionCases := recursionCases.push (← recursionOptLoopCase ps 7 (some 3))
  recursionCases := recursionCases.push (← recursionRevOntoCase ps [1, 2, 3] [0])
  recursionCases := recursionCases.push (← recursionCollectPrefixesCase ps [1, 2, 3] [9] [[8]])
  recursionCases := recursionCases.push (← recursionZigzagCase ps [1, 2, 3] [8] [9])
  recursionCases := recursionCases.push (← recursionTreeCase ps 0 (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))))
  recursionCases := recursionCases.push (← recursionTreeCase ps 4 (.leaf 2))
  return Json.mkObj [
    ("paid_leave", Json.arr (← fixedPaidLeaveCases ps)),
    ("payroll", Json.arr (← fixedPayrollCases ps)),
    ("authorization", Json.arr (← fixedAuthorizationCases ps)),
    ("leave_authorization", Json.arr (← fixedLeaveAuthorizationCases ps)),
    ("supervises", Json.arr (← fixedSupervisesCases ps)),
    ("list_and_option", Json.arr (← fixedListAndOptionCases ps)),
    ("shadowing", Json.arr shadowCases),
    ("edge_cases", Json.arr (← fixedEdgeCases ps)),
    ("name_collisions", Json.arr nameCollisionCases),
    ("neutral_business", Json.arr neutralCases),
    ("recursion", Json.arr recursionCases)]

/-! ## JSON input mode -/

private def requiredField [FromJson α] (j : Json) (key : String) : IO α :=
  match j.getObjValAs? α key with
  | .ok v => pure v
  | .error err => oracleFail s!"oracle input: field '{key}': {err}"

private def optionalNatField (j : Json) (key : String) : IO (Option Nat) :=
  match j.getObjVal? key with
  | .ok .null => pure none
  | .ok v => match fromJson? v with
    | .ok n => pure (some n)
    | .error err => oracleFail s!"oracle input: field '{key}': {err}"
  | .error err => oracleFail s!"oracle input: field '{key}': {err}"

private def inputPaidLeave (ps : Programs) (j : Json) : IO Json := do
  paidLeaveCase ps (← requiredField j "total") (← requiredField j "used") (← requiredField j "requested")
    (← requiredField j "tenure") (← requiredField j "max_carryover") (← requiredField j "min_tenure_months")
    (← requiredField j "allow_negative")

private def inputPayroll (ps : Programs) (j : Json) : IO Json := do
  payrollCase ps (← requiredField j "emp_kind") (← requiredField j "emp_rate") (← requiredField j "base")
    (← requiredField j "overtime_hours") (← requiredField j "overtime_rate") (← requiredField j "tax_percent")
    (← requiredField j "deduction")

private def inputAuthorization (ps : Programs) (j : Json) : IO Json := do
  authorizationCase ps (← requiredField j "role_kind") (← requiredField j "role_dept")
    (← requiredField j "action_kind") (← requiredField j "action_amount") (← requiredField j "res_dept")
    (← requiredField j "res_archived") (← requiredField j "res_limit")

private def inputLeaveAuthorization (ps : Programs) (j : Json) : IO Json := do
  leaveAuthorizationCase ps (← requiredField j "actor_id") (← requiredField j "actor_role_kind")
    (← requiredField j "actor_role_dept") (← requiredField j "action") (← requiredField j "owner_id")
    (← requiredField j "owner_role_kind") (← requiredField j "owner_role_dept")

private def inputSupervises (ps : Programs) (j : Json) : IO Json := do
  supervisesCase ps (← requiredField j "supervisor_kind") (← requiredField j "supervisor_dept")
    (← requiredField j "subordinate_kind") (← requiredField j "subordinate_dept")

private def inputListAndOption (ps : Programs) (j : Json) : IO Json := do
  match (← requiredField j "kind" : String) with
  | "nat_list" => natListCase ps (← requiredField j "xs")
  | "int_filter" => intFilterCase ps (← requiredField j "xs")
  | "int_divmod" => intDivModCase ps (← requiredField j "a") (← requiredField j "b")
  | "nat_divmod" => natDivModCase ps (← requiredField j "a") (← requiredField j "b")
  | "nat_shr" => natShiftRightCase ps (← requiredField j "a") (← requiredField j "b")
  | "opt_add" => optionAddCase ps (← optionalNatField j "opt") (← requiredField j "y")
  | "safe_div_opt" => safeDivideOptCase ps (← requiredField j "a") (← requiredField j "b")
  | "greet" => greetCase ps (← requiredField j "name") (← requiredField j "vip")
  | "string_size" => stringSizeCase ps (← requiredField j "s")
  | kind => oracleFail s!"oracle input: unknown list_and_option kind {kind}"

private def inputEdgeCases (ps : Programs) (j : Json) : IO Json := do
  match (← requiredField j "kind" : String) with
  | "arith" => arithCase ps (← requiredField j "n") (← requiredField j "i")
  | "sum_list_tr" => sumListTrCase ps (← requiredField j "xs") (← requiredField j "acc")
  | "format_int" => formatIntCase ps (← requiredField j "i")
  | kind => oracleFail s!"oracle input: unknown edge_cases kind {kind}"

private def inputNameCollisions (ps : Programs) (j : Json) : IO Json := do
  match (← requiredField j "kind" : String) with
  | "nat_pow_shl" => return ← natPowShiftLeftCase ps (← requiredField j "a") (← requiredField j "b")
  | "public" => do
    let n : Nat ← requiredField j "n"
    let a : Nat ← requiredField j "a"
    let b : Nat ← requiredField j "b"
    let hash : String ← requiredField j "hash"
    let items : List Nat ← requiredField j "items"
    return ← nameCollisionPublicCase ps n a b hash items
  | kind => oracleFail s!"oracle input: unknown name_collisions kind {kind}"

private def inputShadowing (ps : Programs) (j : Json) : IO Json := do
  shadowingCase ps (← requiredField j "a") (← requiredField j "b")

private def inputNeutralBusiness (ps : Programs) (j : Json) : IO Json := do
  neutralBusinessCase ps (← requiredField j "units") (← requiredField j "unit_price")
    (← requiredField j "discount")

private def recursionCase (ps : Programs) (j : Json) : IO Json := do
  match (← requiredField j "kind" : String) with
  | "parity" => return ← recursionParityCase ps (← requiredField j "n")
  | "sum_list" => return ← recursionSumListCase ps (← requiredField j "xs")
  | "option_loop" => return ← recursionOptLoopCase ps (← requiredField j "n") (← optionalNatField j "start")
  | "rev_onto" => return ← recursionRevOntoCase ps (← requiredField j "xs") (← requiredField j "acc")
  | "collect_prefixes" => do
    let xs ← requiredField j "xs"
    let acc ← requiredField j "acc"
    let seen ← requiredField j "seen"
    recursionCollectPrefixesCase ps xs acc seen
  | "zigzag" => do
    let xs ← requiredField j "xs"
    let a ← requiredField j "a"
    let b ← requiredField j "b"
    recursionZigzagCase ps xs a b
  | "tree" => do
    let depth ← requiredField j "depth"
    let tree ← parseRecursionTree (← requiredField j "tree")
    return ← recursionTreeCase ps depth tree
  | kind => oracleFail s!"oracle input: unknown recursion kind {kind}"

private def nestedStructsCase (ps : Programs) (j : Json) : IO Json := do
  match (← requiredField j "kind" : String) with
  | "invoice" =>
    let cents : Nat ← requiredField j "cents"
    let tax : Nat ← requiredField j "tax"
    let invoice : Examples.NestedStructs.Invoice := ⟨⟨cents⟩, tax⟩
    let invoiceVal := ctorVal "Examples.NestedStructs.Invoice" "mk" [.nat cents, .nat tax]
    let total := Examples.NestedStructs.invoiceGrandTotalCents invoice
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.invoiceGrandTotalCents" [invoiceVal] (toJson total)
    let made := Examples.NestedStructs.makeInvoice cents
    let madeJson := Json.mkObj [("cents", toJson made.total.cents), ("tax", toJson made.tax)]
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.makeInvoice" [.nat cents] madeJson
    return Json.mkObj [("kind", "invoice"), ("cents", toJson cents), ("tax", toJson tax),
      ("total", toJson total), ("made", madeJson)]
  | "money" =>
    let a : Nat ← requiredField j "a"
    let b : Nat ← requiredField j "b"
    let result := Examples.NestedStructs.addMoney ⟨a⟩ ⟨b⟩
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.addMoney" [.nat a, .nat b] (toJson result.cents)
    return Json.mkObj [("kind", "money"), ("a", toJson a), ("b", toJson b), ("sum", toJson result.cents)]
  | "wallet" =>
    let coins : List Nat ← requiredField j "coins"
    let owner : String ← requiredField j "owner"
    let wallet : Examples.NestedStructs.Wallet := ⟨coins.map Examples.NestedStructs.Money.mk, owner⟩
    let walletVal := ctorVal "Examples.NestedStructs.Wallet" "mk" [.list (coins.map Val.nat), .string owner]
    let sum := Examples.NestedStructs.sumCoins wallet.coins
    let total := Examples.NestedStructs.walletTotalCents wallet
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.sumCoins" [.list (coins.map Val.nat)] (toJson sum)
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.walletTotalCents" [walletVal] (toJson total)
    return Json.mkObj [("kind", "wallet"), ("coins", toJson coins), ("owner", toJson owner),
      ("sum", toJson sum), ("total", toJson total)]
  | "price" =>
    let currency : String ← requiredField j "currency"
    let cents : Nat ← requiredField j "cents"
    let (currencyValue, currencyVal) := if currency == "yen" then
      (Examples.NestedStructs.Currency.yen, ctorVal "Examples.NestedStructs.Currency" "yen" [])
      else (Examples.NestedStructs.Currency.usd, ctorVal "Examples.NestedStructs.Currency" "usd" [])
    let price : Examples.NestedStructs.Price := ⟨⟨currencyValue⟩, cents⟩
    let priceVal := ctorVal "Examples.NestedStructs.Price" "mk" [currencyVal, .nat cents]
    let isYen := Examples.NestedStructs.isYenPrice price
    let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.isYenPrice" [priceVal] (toJson isYen)
    return Json.mkObj [("kind", "price"), ("currency", toJson currency), ("cents", toJson cents), ("is_yen", toJson isYen)]
  | "order_line" =>
    let amount : Nat ← requiredField j "amount"
    let note : String ← requiredField j "note"
    if hAmount : 0 < amount then
      let line : Examples.NestedStructs.OrderLine := ⟨⟨amount, hAmount⟩, note⟩
      let lineVal := ctorVal "Examples.NestedStructs.OrderLine" "mk" [.nat amount, .string note]
      let result := Examples.NestedStructs.orderLineAmount line
      let _ ← assertThreeWay ps.nestedStructs "Examples.NestedStructs.orderLineAmount" [lineVal] (toJson result)
      return Json.mkObj [("kind", "order_line"), ("amount", toJson amount), ("note", toJson note), ("result", toJson result)]
    else oracleFail "oracle input: order_line amount must satisfy the erased PositiveQuantity invariant"
  | kind => oracleFail s!"oracle input: unknown nested_structs kind {kind}"

private def evaluateInput (ps : Programs) (input : Json) : IO Json := do
  let sections : List (String × (Programs → Json → IO Json)) := [
    ("paid_leave", inputPaidLeave), ("payroll", inputPayroll), ("authorization", inputAuthorization),
    ("leave_authorization", inputLeaveAuthorization), ("supervises", inputSupervises),
    ("list_and_option", inputListAndOption), ("shadowing", inputShadowing),
    ("edge_cases", inputEdgeCases), ("name_collisions", inputNameCollisions),
    ("neutral_business", inputNeutralBusiness), ("recursion", recursionCase),
    ("nested_structs", nestedStructsCase)]
  let some topLevel := input.getObj?.toOption
    | oracleFail "oracle input: top level must be a JSON object"
  for (key, _) in topLevel.toList do
    unless sections.any (·.1 == key) do
      oracleFail s!"oracle input: unknown section '{key}'"
  let mut output : List (String × Json) := []
  for (key, build) in sections do
    match input.getObjVal? key with
    | .error _ => pure ()
    | .ok (.arr items) => output := output ++ [(key, Json.arr (← items.mapM (build ps)))]
    | .ok _ => oracleFail s!"oracle input: section '{key}' must be an array"
  return Json.mkObj output

def main (args : List String) : IO Unit := do
  let ps ← loadPrograms
  match args with
  | [] =>
    let base ← fixedVectors ps
    let nestedInputs := [
      Json.mkObj [("kind", "invoice"), ("cents", toJson 100), ("tax", toJson 2)],
      Json.mkObj [("kind", "money"), ("a", toJson 4), ("b", toJson 9)],
      Json.mkObj [("kind", "wallet"), ("coins", toJson ([2, 3, 5] : List Nat)), ("owner", "Ada")],
      Json.mkObj [("kind", "price"), ("currency", "yen"), ("cents", toJson 100)],
      Json.mkObj [("kind", "price"), ("currency", "usd"), ("cents", toJson 100)],
      Json.mkObj [("kind", "order_line"), ("amount", toJson 3), ("note", "paper")]]
    let nested ← nestedInputs.mapM (nestedStructsCase ps)
    let publicCollision ← nameCollisionPublicCase ps 7 4 2 "hash-value" [0, 1, 2, 3, 4]
    match base.getObj?.toOption with
    | some object =>
      let fields := object.toList.filter fun (key, _) => key != "name_collisions"
      let existingCollisions := (object.toList.find? fun (key, _) => key == "name_collisions").map (·.2)
        |>.getD (Json.arr #[])
      let collisions := match existingCollisions.getArr? with
        | .ok rows => rows.push publicCollision
        | .error _ => #[publicCollision]
      IO.println (Json.mkObj (fields ++ [
        ("name_collisions", Json.arr collisions), ("nested_structs", Json.arr nested.toArray)])).compress
    | none => oracleFail "internal error: fixed oracle root is not an object"
  | ["--input", path] =>
    let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    IO.println (← evaluateInput ps parsed).compress
  | _ => oracleFail "usage: lean_oracle [--input <vectors.json>]"
