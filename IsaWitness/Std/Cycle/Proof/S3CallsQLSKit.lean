module
public import ArmFull
public import Std.Data.ExtHashMap.Basic
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSFrames2
public import IsaWitness.Std.Kit.Memory.Defs.Security
public import IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all Std.Data.ExtDHashMap.Basic
import all ArmFull
import all Std.Data.ExtHashMap.Basic
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! Cleanup 2.1 / decision 181: success-path frames of the six memory calls for the access-descriptor inputs,
and the census closer `ca_okacc`. A descriptor computed before an earlier memory call of the same instruction
keeps its `el`/`ss`/`transactional` relative to the later call's state, because a successful memory call leaves
`PSTATE.EL`, `Mem.security0` and `Mem.tmeFlag` unchanged. The frames are proved from the frozen source by
`source_success_projection_frame`, with no premise. -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

/-- The six memory calls with a proved success-path frame for `accInputs`. -/
@[expose] def OkFramed : {α : Type} → Mem.Call α → Prop
  | _, .read .. => True
  | _, .readP .. => True
  | _, .write .. => True
  | _, .writeP .. => True
  | _, .setExclusive .. => True
  | _, .exclusivePass .. => True
  | _, _ => False

/-- Decision 181: a successful `read`/`readP`/`write`/`writeP`/`setExclusive`/`exclusivePass` call leaves the
descriptor inputs unchanged. -/
theorem memCall_ok_accInputs {α : Type} {m : Mem.Call α}
    (hk : OkFramed m)
    {s t : State} {v : α} (h : (Call.mem m).run s = .ok v t) : accInputs t = accInputs s := by
  cases m with
  | read va n acc => exact memRead_ok_accInputs va n acc s v t h
  | readP va n acc p => exact memReadP_ok_accInputs va n acc p s v t h
  | write va n acc x => exact memSet_ok_accInputs va n acc x s v t h
  | writeP va n acc p x => exact memSetP_ok_accInputs va n acc p x s v t h
  | setExclusive va n => exact setExclusive_ok_accInputs va n s v t h
  | exclusivePass va n => exact exclusivePass_ok_accInputs va n s v t h
  | _ => exact hk.elim

/-- The three descriptor-input equations at the later call's state `u` (`t.regs = u.regs`). -/
theorem okAcc_of {α : Type} {m : Mem.Call α}
    {s t u : State} {v : α} (h : (Call.mem m).run s = .ok v t) (e : t.regs = u.regs) (hk : OkFramed m) :
    u.regs.PSTATE.EL = s.regs.PSTATE.EL ∧ Mem.security0 u.regs = Mem.security0 s.regs ∧
      Mem.tmeFlag u.regs = Mem.tmeFlag s.regs := by
  have hf := memCall_ok_accInputs hk h
  simp only [accInputs, Prod.mk.injEq] at hf
  rw [← e]; exact hf

end IsaWitness.Std.Cycle.Proof.S3CallsQ

namespace IsaWitness.Std.Cycle.Proof.S3CallsQ
open Lean Meta Elab Tactic

/-- For every `(Call.mem m).run s = .ok v t` with `t.regs = u.regs` in context, add the three descriptor-input
equations `okEL/okSS/okTX` relating `u` to `s`. -/
meta def okAccFacts : TacticM (Array (Name × Name × Name)) := do
  let mut out := #[]
  let mut i := 0
  let (runs, regEqs) ← withMainContext do
    let mut runs : Array FVarId := #[]
    let mut regEqs : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some (_, l, r) := ty.eq? | continue
      if r.isAppOf ``EStateM.Result.ok then
        if (l.getAppFn.constName? == some ``Call.run) then runs := runs.push d.fvarId
      else if l.isProj || (match l.getAppFn.constName? with | some (.str _ "regs") => true | _ => false) then
        regEqs := regEqs.push d.fvarId
    pure (runs, regEqs)
  trace[Meta.debug] "okAccFacts: {runs.size} runs, {regEqs.size} regs equations"
  for hr in runs do
    for he in regEqs do
      let n1 := Name.mkSimple s!"okEL{i}"
      let n2 := Name.mkSimple s!"okSS{i}"
      let n3 := Name.mkSimple s!"okTX{i}"
      let saved ← saveState
      let mut ok := false
      try
        let pf ← withMainContext do
          let pf ← mkAppOptM ``okAcc_of #[none, none, none, none, none, none, Expr.fvar hr, Expr.fvar he, mkConst ``True.intro]
          check pf
          instantiateMVars pf
        let g ← getMainGoal
        let (_, g') ← (← g.assert `okAll (← inferType pf) pf).intro1P
        replaceMainGoal [g']
        evalTactic (← `(tactic| obtain ⟨$(mkIdent n1), $(mkIdent n2), $(mkIdent n3)⟩ := $(mkIdent `okAll)))
        ok := true
      catch ex =>
        trace[Meta.debug] "okAccFacts: {ex.toMessageData}"
        saved.restore
      if ok then
        out := out.push (n1, n2, n3)
        i := i + 1
  return out

/-- Only add the success-path facts (diagnostic). -/
elab "ca_okfacts" : tactic => do
  let fs ← okAccFacts
  logInfo m!"ca_okfacts: {fs.size} fact triples"

/-- Close a descriptor-input disjunct (`acc.el = u.regs.PSTATE.EL ∨ …`) along a successful earlier memory call. -/
elab "ca_okacc_core" : tactic => do
  let facts ← okAccFacts
  -- Chains of successful calls: rewrite through every gathered fact of one field (later state to earlier).
  let els := facts.map (fun (a, _, _) => mkIdent a)
  let sss := facts.map (fun (_, b, _) => mkIdent b)
  let txs := facts.map (fun (_, _, c) => mkIdent c)
  for ns in [els, sss, txs] do
    if ns.isEmpty then continue
    let ok ← observing? (evalTactic (← `(tactic| (left; simp only [$[$ns:ident],*]; (try (first | rfl | (simp; done))); done))))
    if ok.isSome then return
    let ok ← observing? (evalTactic (← `(tactic| (left; rw [$[$ns:ident],*]; (try (first | rfl | (simp; done))); done))))
    if ok.isSome then return
  throwError "ca_okacc: no successful-call frame closes the goal"

/-- Cheap guard: the goal is a descriptor-input disjunction `_ = _ ∨ _`. -/
elab "ca_okguard" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if !(t.isAppOfArity ``Or 2 && (t.getArg! 0).isAppOfArity ``Eq 3) then
    throwError "ca_okguard: not an equation disjunction"
  -- Only when the descriptor side does not mention the call state of the other side: a descriptor computed
  -- at the call state itself is closed by the ordinary `ca_close` alternatives.
  let eq := t.getArg! 0
  let lhs := eq.getArg! 1
  let rhs := eq.getArg! 2
  let rhsFVars := (Lean.collectFVars {} rhs).fvarIds
  if rhsFVars.isEmpty || rhsFVars.any (fun f => lhs.containsFVar f) then
    throwError "ca_okguard: descriptor at the call state"

/-- `ca_close` alternative (decision 181): flatten the path guard, then close along successful earlier memory calls. -/
macro "ca_okacc" : tactic => `(tactic| (ca_okguard; ca_flat; (try simp only [Bool.and_eq_true] at *); ca_flat; ca_okacc_core))

macro_rules | `(tactic| ca_close) => `(tactic| ca_okacc)

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
