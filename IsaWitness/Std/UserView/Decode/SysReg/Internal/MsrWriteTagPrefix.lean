/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWritePostTagCalls
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteResultTags
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg23
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg45
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PmuCounterMask
public import IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PmuCounterMask
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Forms.System IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.UserView.Decode.MsrWriteTags
open MsrTags IsaWitness.Std.SysTable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
theorem kse_autoGen_sysRegWrite (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hop0 : op0 = 2#2 ∨ op0 = 3#2) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite
  exact kse_chain_seg (kseg_sysRegWrite_seg0 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg1 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg2 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg3 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg4 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg5 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg6 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_sysRegWrite_seg7 el op0 op1 CRn op2 CRm t hop0 ht0 ht31

/-- User state facts needed before the raw write and preservation of the caller's
entry predicate across the two updates made by the outer Sail wrapper. -/
def Inputs (rt : BitVec 5) (I : State → Prop) : Prop :=
  ∀ s, I s → SysEl0Ctx s.regs ∧
    (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧ featureAt s.regs .FEAT_AA32EL3 = false) ∧
    featureAt s.regs .FEAT_AA64EL0 = true ∧
    (∀ u : State, u.regs = s.regs → I u) ∧ I {s with regs := Register.__clock_divider.set 63 s.regs} ∧
    (∀ v, ∃ u, X_set rt.toNat 64 v s = .ok () u ∧ I u)


private def KeepsSysWritePres (t : BitVec 5) (I : State → Prop) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, Inputs t I → I s →
    match m s with
    | .ok (.ok _) u => I u
    | .ok (.error (.inr _)) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem kswp_of_ksmer (t : BitVec 5) (I : State → Prop) {α : Type} {m : SailME Unit α}
    (hm : KeepsSysEl0MERead m) : KeepsSysWritePres t I m := by
  intro s ctx hr
  have hctx := (ctx s hr).1
  have h := hm s hctx
  cases o : m s with
  | ok r u =>
    rw [o] at h
    cases r with
    | ok _ => dsimp only; exact (ctx s hr).2.2.2.1 _ h
    | error e => cases e with
      | inr _ => exact ⟨h ▸ hctx.el0, h ▸ hctx.a64⟩
      | inl err => cases err <;> exact h
  | error e u => rw [o] at h; cases e <;> exact h

private theorem kswp_pmuCounterMask (t : BitVec 5) (I : State → Prop) :
    KeepsSysWritePres t I (liftM (PMUCounterMask ()) : SailME Unit (BitVec 64)) := by
  intro s ctx hr
  obtain ⟨hctx, hno32, haa64, same, _, _⟩ := ctx s hr
  obtain ⟨mask, hrun⟩ := pmuMask_run s hctx.el0 hctx.a64 hno32 haa64 hctx.pmu
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, EStateM.bind, pure, EStateM.pure, hrun]
  exact same _ (skipState_regs _ _)

private theorem kswp_writeCd (t : BitVec 5) (I : State → Prop) :
    KeepsSysWritePres t I (liftM (writeReg Register.__clock_divider 63) : SailME Unit Unit) := by
  intro s ctx hr
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    writeReg, PreSail.writeReg_apply]
  exact (ctx s hr).2.2.2.2.1

private theorem kswp_x_set (t : BitVec 5) (I : State → Prop) (v : BitVec 64) :
    KeepsSysWritePres t I (liftM (X_set t.toNat 64 v) : SailME Unit Unit) := by
  intro s ctx hr
  obtain ⟨u, ran, live⟩ := (ctx s hr).2.2.2.2.2 v
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, ran]
  exact live

private theorem kswp_pure (t : BitVec 5) (I : State → Prop) {α : Type} (a : α) :
    KeepsSysWritePres t I (pure a : SailME Unit α) := fun _ _ hr => hr

private theorem kswp_throwUndef (t : BitVec 5) (I : State → Prop) {α : Type} :
    KeepsSysWritePres t I (sailThrow (.Error_Undefined ()) : SailME Unit α) := fun _ _ _ => Or.inl rfl

private theorem kswp_bind (t : BitVec 5) (I : State → Prop) {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysWritePres t I m) (hk : ∀ a, KeepsSysWritePres t I (k a)) :
    KeepsSysWritePres t I (m >>= k) := by
  intro s ctx hr
  have h1 := hm s ctx hr
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r u =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a u ctx h1
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kswp_ite (t : BitVec 5) (I : State → Prop) {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysWritePres t I a) (hb : ¬ c → KeepsSysWritePres t I b) :
    KeepsSysWritePres t I (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksr_currentSecurityState : KeepsSysEl0Read (CurrentSecurityState ()) := by
  intro s ctx
  have h := kr_currentSecurityState_at s ctx.el0 ctx.noRme
  cases o : CurrentSecurityState () s with
  | ok a u => rw [o] at h; exact h
  | error e u => rw [o] at h; cases e <;> exact h

private theorem ksr_getNumEventCounters : KeepsSysEl0Read (GetNumEventCounters ()) := by
  rw [getNumEventCounters_eq]; exact ksr_of_kr (kr_readReg _)

private theorem ksmer_throwUndef {α : Type} :
    KeepsSysEl0MERead (sailThrow (.Error_Undefined ()) : SailME Unit α) := fun _ _ => Or.inl rfl

open Lean Elab Tactic Meta in
elab "msr_tag_lift_const " c:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let lhs := t.getAppArgs.back!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
         lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  let inner := lhs.getAppArgs.back!.consumeMData
  let name ← resolveGlobalConstNoOverload c
  guard (inner.getAppFn.isConstOf name)

macro "msr_tag_pres_step" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine kswp_bind _ _ ?_ (fun _ => ?_))
  | (ev_head ite; refine kswp_ite _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact kswp_pure _ _ _)
  | (ev_head ArmFull.sailThrow; exact kswp_throwUndef _ _)
  | (msr_tag_lift_const ArmFull.Functions.PMUCounterMask; exact kswp_pmuCounterMask _ _)
  | (msr_tag_lift_const ArmFull.writeReg; exact kswp_writeCd _ _)
  | (msr_tag_lift_const Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kswp_writeCd _ _)
  | (msr_tag_lift_const ArmFull.Functions.X_set; exact kswp_x_set _ _ _)
  | (apply kswp_of_ksmer; first
      | ksmer_step_no_unfold
      | (apply ksmer_of_ksr; exact ksr_currentSecurityState)
      | (apply ksmer_of_ksr; exact ksr_getNumEventCounters)))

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

private def TaggedPrefix (rt : BitVec 5) (I : State → Prop) {α : Type} (p : SailME Unit α) : Prop :=
  ∀ s, Inputs rt I → I s →
    Checked EarlyValue (p s)

private theorem allowed_arch {e : exception} (h : e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()) :
    Allowed (.User e) := by rcases h with rfl | rfl <;> trivial

private theorem allowed_kse {α : Type} {m : SailM α} (h : KeepsSysEl0 m) (s : State) (ctx : SysEl0Ctx s.regs) :
    Checked (fun _ => True) (m s) := by
  have live := h s ctx
  cases r : m s with
  | ok => trivial
  | error err t =>
    rw [r] at live
    cases err <;> first | exact allowed_arch live | trivial

private theorem prefixTagIte (rt : BitVec 5) (I : State → Prop) {α : Type} {p : Prop} {i : Decidable p}
    {a b : SailME Unit α} (ha : p → TaggedPrefix rt I a) (hb : ¬p → TaggedPrefix rt I b) :
    TaggedPrefix rt I (@ite _ p i a b) := by
  cases i with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h

private theorem prefixTagDone (rt : BitVec 5) (I : State → Prop) {α : Type} {a : SailME Unit α}
    (h : Early a) : TaggedPrefix rt I a := fun s _ _ => h s

private theorem prefixTagBind (rt : BitVec 5) (I : State → Prop) {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (first : KeepsSysWritePres rt I m) (next : ∀ a, TaggedPrefix rt I (k a)) :
    TaggedPrefix rt I (m >>= k) := by
  intro s ctx reach
  have h := first s ctx reach
  cases o : m s with
  | error e t =>
    rw [o] at h
    cases e <;> simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o, Checked, EarlyValue] <;>
      first | exact allowed_arch h | trivial
  | ok v t =>
    rw [o] at h
    cases v with
    | ok v => simpa only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o] using next v t ctx h
    | error e =>
      cases e with
      | inl err =>
        cases err <;> simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o, pure, EStateM.pure, Checked, EarlyValue] <;>
          first | exact allowed_arch h | trivial
      | inr val => simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o, pure, EStateM.pure, Checked, EarlyValue]

private theorem prefixTagRaw (rt : BitVec 5) (I : State → Prop) {α β : Type} {m : SailM α} {k : α → SailME Unit β}
    (raw : KeepsSysEl0 m) (post : ∀ v, Early (k v)) :
    TaggedPrefix rt I ((liftM m : SailME Unit α) >>= k) := by
  intro s ctx reach
  have tags := allowed_kse raw s (ctx s reach).1
  cases o : m s with
  | ok v t =>
    simpa only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
      bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, o] using post v t
  | error e t =>
    simpa only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
      bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, o, Checked, EarlyValue] using (show Allowed e from by simpa only [o, Checked, EarlyValue] using tags)

private theorem runTagPrefix (rt : BitVec 5) (s : State) (I : State → Prop) (ctx : Inputs rt I) (live : I s)
    {p : SailME Unit Unit} (h : TaggedPrefix rt I p) :
    Checked (fun _ => True) (SailME.run p s) := by
  have hx := h s ctx live
  unfold SailME.run PreSail.PreSailME.run
  cases o : p s with
  | error e t => simpa only [bind, EStateM.bind, ExceptT.run, o, Checked, EarlyValue] using (show Allowed e from by simpa only [o, Checked, EarlyValue] using hx)
  | ok v t =>
    rw [o] at hx
    rcases v with (e | v) | v
    · simpa only [bind, EStateM.bind, ExceptT.run, o, throwThe, throw, MonadExceptOf.throw, EStateM.throw, Checked, EarlyValue] using hx
    · simp only [bind, EStateM.bind, ExceptT.run, o, pure, EStateM.pure, Checked, EarlyValue]
    · simp only [bind, EStateM.bind, ExceptT.run, o, pure, EStateM.pure, Checked, EarlyValue]

private theorem tags_of_checked {α : Type} {m : SailM α} {s : State} (checked : Checked (fun _ => True) (m s)) :
    AvoidsSErrorAt m s ∧ NoSee (m s) := by
  refine ⟨?_, ?_⟩
  · intro b t failed
    rw [failed] at checked
    exact checked
  · cases h : m s with
    | ok => trivial
    | error err t =>
      rw [h] at checked
      cases err <;> first | trivial | (rename_i e; cases e <;> first | rfl | exact False.elim checked)
end IsaWitness.Std.UserView.Decode.MsrWriteTags
end
