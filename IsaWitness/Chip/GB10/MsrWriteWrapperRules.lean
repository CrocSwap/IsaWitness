/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrDebugTransferPhase
public import IsaWitness.Chip.GB10.MsrWritePhaseRules
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip.GB10.MsrWritePhaseRules
public import IsaWitness.Chip.GB10.MsrWriteDispatcherPhase
public import IsaWitness.Chip.GB10.MsrWritePhaseCounters
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import all IsaWitness.Chip.GB10.MsrWritePhaseEffects
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SysTableCore
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import Lean
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The lift into the early-return monad preserves a certified read/write pair. -/
theorem liftedPair {ε α β : Type} (a : SailM α) (b : α → SailM β)
    (safe : Keeps (a >>= b)) : KeepsME (do let v ← (liftM a : SailME ε α); liftM (b v)) := by
  have liftEq : (do let v ← (liftM a : SailME ε α); liftM (b v)) = (liftM (a >>= b) : SailME ε β) := by
    funext s
    cases h : a s with
    | ok v t =>
      cases hb : b v t <;>
        simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
          ExceptT.mk, Functor.map, EStateM.map, pure, EStateM.pure, bind, EStateM.bind, h, hb]
    | error err t =>
      simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
        ExceptT.mk, Functor.map, EStateM.map, pure, EStateM.pure, bind, EStateM.bind, h]
  rw [liftEq]
  exact msr_liftME _ safe

theorem liftedPair_bind {ε α β γ : Type} (a : SailM α) (b : α → SailM β) (k : β → SailME ε γ)
    (safe : Keeps (a >>= b)) (next : ∀ v, KeepsME (k v)) :
    KeepsME (do let v ← (liftM a : SailME ε α); let u ← (liftM (b v) : SailME ε β); k u) := by
  rw [← bind_assoc]
  exact msr_bindME (liftedPair a b safe) next

theorem Write.DBGCLAIMCLR_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.DBGCLAIMCLR_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.DBGDTRRX_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.DBGDTRRX_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.DBGDTRTX_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.DBGDTRTX_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.EDPRSR : ∀ v, Keeps (ArmFull.writeReg Register.EDPRSR v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICH_VMCR_EL2 : ∀ v, Keeps (ArmFull.writeReg Register.ICH_VMCR_EL2 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_BPR0_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_BPR0_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_BPR1_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_BPR1_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_CTLR_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_CTLR_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_IGRPEN0_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_IGRPEN0_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_IGRPEN1_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_IGRPEN1_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.ICV_PMR_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.ICV_PMR_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.OSLSR_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.OSLSR_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMCCFILTR_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMCCFILTR_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMCCNTR_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMCCNTR_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMCNTENCLR_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMCNTENCLR_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMCNTENSET_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMCNTENSET_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMEVCNTR_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMEVCNTR_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMEVTYPER_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMEVTYPER_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMINTENCLR_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.PMINTENCLR_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMINTENSET_EL1 : ∀ v, Keeps (ArmFull.writeReg Register.PMINTENSET_EL1 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMOVSCLR_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMOVSCLR_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.PMOVSSET_EL0 : ∀ v, Keeps (ArmFull.writeReg Register.PMOVSSET_EL0 v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.__clock_divider : ∀ v, Keeps (ArmFull.writeReg Register.__clock_divider v : SailM PUnit) := by
  intro v; msr_concrete_write

theorem Write.__trcclaim_tags : ∀ v, Keeps (ArmFull.writeReg Register.__trcclaim_tags v : SailM PUnit) := by
  intro v; msr_concrete_write

open Lean Elab Tactic in
elab "msr_wrapper_write" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  guard (t.getAppFn.isConstOf ``Keeps)
  let p := t.getAppArgs.back!.consumeMData
  guard (p.getAppFn.isConstOf ``ArmFull.writeReg || p.getAppFn.isConstOf ``PreSail.writeReg)
  let args := p.getAppArgs
  let some reg := args[args.size - 2]!.consumeMData.getAppFn.constName? | failure
  if reg == ``Register.MDCCSR_EL0 then
    evalTactic (← `(tactic| exact mdccsr_write _))
  else
    let proof := mkCIdent (`IsaWitness.Chip.GB10.MsrPhase.Write ++ .mkSimple reg.getString!)
    evalTactic (← `(tactic| exact $proof _))
open Lean Elab Tactic in
elab "msr_me_goal" : tactic => do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  guard (t.getAppFn.isConstOf ``KeepsME)

macro "msr_wrapper_step" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | msr_wrapper_write
  | (msr_me_goal; first
     | (ev_head Bind.bind; refine msr_bindME ?_ (fun _ => ?_))
     | (ev_head Pure.pure; exact msr_pureME _)
     | (ev_head ite; refine msr_iteME (fun _ => ?_) (fun _ => ?_))
     | (ev_head dite; refine msr_diteME (fun _ => ?_) (fun _ => ?_))
     | (ev_head liftM; refine msr_liftME _ ?_)
     | (ev_head MonadLiftT.monadLift; refine msr_liftME _ ?_)
     | (ev_head MonadLift.monadLift; refine msr_liftME _ ?_)
     | (ev_head ArmFull.SailME.throw; exact msr_throwME _)
     | (ev_head ArmFull.sailThrow; exact msr_throwUserME _)
     | (ev_head Functor.map; refine msr_mapME _ _ ?_))
  | msr_step_no_unfold)

open Lean Elab Tactic in
elab "msr_debug_pair" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  guard (t.getAppFn.isConstOf ``KeepsME)
  let prog := t.getAppArgs.back!.consumeMData
  guard (prog.getAppFn.isConstOf ``Bind.bind)
  let args := prog.getAppArgs
  let lhs := args[args.size - 2]!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
    lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  let name := lhs.getAppArgs.back!.consumeMData.getAppFn.constName?
  let recpt ← if name == some ``DBGDSCRint_read then `(txInt_keeps)
    else if name == some ``DBGDSCRext_read then `(txExt_keeps)
    else if name == some ``EDSCR_read then `(txEdscr_keeps)
    else failure
  evalTactic (← `(tactic| first
    | (refine liftedPair_bind _ _ _ $recpt (fun _ => ?_))
    | exact liftedPair _ _ $recpt))

open Lean Elab Tactic Meta in
/-- Apply the constructor to the existing source arguments and create its proof obligations. -/
private meta def applyWrapperRule (g : MVarId) (name : Name) (args : Array Expr) (introductions : List Nat) :
    TacticM Unit := do
  let mut term := mkAppN (mkConst name) args
  let mut ty ← inferType term
  let mut subgoals := #[]
  for num in introductions do
    let ty' ← whnfForall ty
    let hole ← mkFreshExprSyntheticOpaqueMVar ty'.bindingDomain!
    term := mkApp term hole
    ty := ty'.bindingBody!.instantiate1 hole
    let (_, remaining) ← hole.mvarId!.introNP num
    subgoals := subgoals.push remaining
  g.assign term
  replaceMainGoal subgoals.toList

open Lean Elab Tactic Meta in
/-- Prove a pure value binding for an arbitrary value, so large bitvector updates stay shared. -/
private meta def wrapperValueLet (g : MVarId) (t p : Expr) : TacticM Unit := do
  let .letE n ty value body _ := p | failure
  let pred := mkAppN t.getAppFn t.getAppArgs.pop
  let k := Expr.lam n ty (mkApp (pred.liftLooseBVars 0 1) body) .default
  let hole ← mkFreshExprSyntheticOpaqueMVar (.forallE n ty k.bindingBody! .default)
  g.assign (mkApp hole value)
  let (_, goal) ← hole.mvarId!.introNP 1
  replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- Traverse the original wrapper once, keeping generated calls and the three TXfull pairs intact. -/
elab "msr_source_cut" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let me := t.getAppFn.isConstOf ``KeepsME
  guard (me || t.getAppFn.isConstOf ``Keeps)
  let args := t.getAppArgs
  let p := args.back!.consumeMData
  let head := p.getAppFn.consumeMData
  if let .letE _ ty _ _ _ := p then
    if ty.isForall then return ← evalTactic (← `(tactic| ev_jp))
    return ← wrapperValueLet g t p
  if head.isLambda then return ← evalTactic (← `(tactic| ev_beta))
  if head.isFVar then return ← evalTactic (← `(tactic| ev_hyp))
  let some n := head.constName? | failure
  let a := p.getAppArgs
  let kinds := if me then #[args[0]!] else #[]
  if n == ``Bind.bind then
    let x := a[a.size-2]!.consumeMData
    if me && [``liftM,``MonadLiftT.monadLift,``MonadLift.monadLift].contains (x.getAppFn.constName?.getD .anonymous) then
      if [some ``DBGDSCRint_read, some ``DBGDSCRext_read,some ``EDSCR_read].contains x.getAppArgs.back!.consumeMData.getAppFn.constName? then
        return ← evalTactic (← `(tactic| msr_debug_pair))
    return ← applyWrapperRule g (if me then ``msr_bindME else ``bind_keeps) (kinds ++ #[a[2]!, a[3]!, x, a.back!]) [0,1]
  if n == ``ite || n == ``dite then
    let name := if n == ``ite then (if me then ``msr_iteME else ``msr_ite) else (if me then ``msr_diteME else ``msr_dite)
    return ← applyWrapperRule g name (args.pop ++ a.extract 1 5) [1,1]
  if n == ``Pure.pure then
    return ← applyWrapperRule g (if me then ``msr_pureME else ``pure_keeps) (args.pop.push a.back!) []
  if [``liftM,``MonadLift.monadLift,``MonadLiftT.monadLift].contains n && me then
    return ← applyWrapperRule g ``msr_liftME (args.pop.push a.back!) [0]
  if n == ``ArmFull.readReg || n == ``PreSail.readReg then
    return ← applyWrapperRule g ``read_keeps (args.pop.push a.back!) []
  if n == ``ArmFull.writeReg || n == ``PreSail.writeReg then
    let some reg := a[a.size-2]!.consumeMData.getAppFn.constName? | failure
    let sym := if reg == ``Register.MDCCSR_EL0 then ``mdccsr_write else `IsaWitness.Chip.GB10.MsrPhase.Write ++ .mkSimple reg.getString!
    return ← applyWrapperRule g sym #[a.back!] []
  if n == ``ArmFull.SailME.throw || n == ``PreSail.PreSailME.throw then
    return ← applyWrapperRule g ``msr_throwME (args.pop.push a.back!) []
  if n == ``ArmFull.Functions.AArch64_SystemAccessTrap then
    return ← evalTactic (← `(tactic| apply trap_keeps <;> decide))
  if (`ArmFull.Functions).isPrefixOf n then
    if (← getEnv).contains (`IsaWitness.Chip.GB10.MsrPhase.Known ++ n) then
      return ← applyWrapperRule g (`IsaWitness.Chip.GB10.MsrPhase.Known ++ n) a []
    if n == ``TakeReset || n == ``CheckOSUnlockCatch then failure
  evalTactic (← `(tactic| msr_wrapper_step))

end IsaWitness.Chip.GB10.MsrPhase
end
