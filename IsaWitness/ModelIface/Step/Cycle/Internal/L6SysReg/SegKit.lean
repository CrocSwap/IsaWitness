/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.Base
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegW

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

/-- Segment-level property for `AArch64_AutoGen_SysReg{Read,Write}__seg<k>`:
a miss (`true`) preserves `ExecInvW W sX`, while a hit (`false`) or model error
lands in terminal mode (`ExecW sX` / `E`). -/
def SegOK (W : Footprint) (sX : State) (E : State → Prop) (m : SailM Bool) : Prop :=
  ∀ s, ExecInvW W sX s →
    match m s with
    | .ok true t => ExecInvW W sX t
    | .ok false t => ExecW sX t
    | .error (.User e) t =>
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
        (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False

theorem seg_miss {W : Footprint} {sX : State} {E : State → Prop} :
    SegOK W sX E (pure true) :=
  fun _ hs => hs

theorem seg_hit {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (hm : GT W sX E m) : SegOK W sX E (m >>= fun _ => pure false) := by
  intro s hs
  have h := hm s hs
  change (match EStateM.bind m (fun _ => pure false) s with
    | .ok true t => ExecInvW W sX t
    | .ok false t => ExecW sX t
    | .error (.User e) t =>
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
        (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False)
  unfold EStateM.bind
  cases hres : m s with
  | ok _ t => rw [hres] at h; exact h
  | error e t =>
    rw [hres] at h
    cases e with
    | User eu => exact h
    | _ => exact h

theorem seg_ite {W : Footprint} {sX : State} {E : State → Prop}
    (c : Prop) [Decidable c] {a b : SailM Bool}
    (ha : SegOK W sX E a) (hb : SegOK W sX E b) :
    SegOK W sX E (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha
  · simp only [hc, ↓reduceIte]; exact hb

theorem seg_ite_h {W : Footprint} {sX : State} {E : State → Prop}
    (c : Prop) [Decidable c] {a b : SailM Bool}
    (ha : c → SegOK W sX E a) (hb : ¬ c → SegOK W sX E b) :
    SegOK W sX E (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem seg_chain {W : Footprint} {sX : State} {E : State → Prop}
    {a : SailM Bool} {b : SailM Unit}
    (ha : SegOK W sX E a) (hb : GT W sX E b) :
    GT W sX E (a >>= fun c => if c = true then b else pure ()) := by
  intro s hs
  have h := ha s hs
  change StepOK (ExecW sX) (Weak W sX) E (EStateM.bind a (fun c => if c = true then b else pure ())
    s)
  unfold EStateM.bind
  cases hres : a s with
  | ok v t =>
    rw [hres] at h
    cases v with
    | true => simp only [↓reduceIte]; exact hb t h
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  | error e t =>
    rw [hres] at h
    cases e with
    | User eu => exact h
    | _ => exact h

/-! ## Bridges from `SystemEl0UndefinedExt` (`burn-5-3007`) and `S3SysRegW03A` (`surge-stageb`) -/

theorem gt_of_el0_undef_rme {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → featureAt s.regs .FEAT_RME = false →
      ∃ s', m s = .error (.User (.Error_Undefined ())) s' ∧
        s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags) :
    GT W sX E m := by
  intro s hs
  have hrme : featureAt s.regs .FEAT_RME = false := hs.1.1.2.1.1.1.2.2.2.2.1
  obtain ⟨s', hrun, hr, hm, ht⟩ := h s hs.1.1.1.1.user.el0 hrme
  rw [hrun]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken]
  exact weakOfInv (sI_same s s' hr hm ht hs)

theorem gt_of_el0_undef_dbg {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {m : SailM α}
    (hdbg89 : ∀ s, ExecInvW W sX s → featureAt s.regs .FEAT_Debugv8p9 = false)
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → featureAt s.regs .FEAT_RME = false →
      featureAt s.regs .FEAT_Debugv8p9 = false →
      ∃ s', m s = .error (.User (.Error_Undefined ())) s' ∧
        s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags) :
    GT W sX E m := by
  intro s hs
  have hrme : featureAt s.regs .FEAT_RME = false := hs.1.1.2.1.1.1.2.2.2.2.1
  obtain ⟨s', hrun, hr, hm, ht⟩ := h s hs.1.1.1.1.user.el0 hrme (hdbg89 s hs)
  rw [hrun]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken]
  exact weakOfInv (sI_same s s' hr hm ht hs)

theorem gt_of_trapOrUndef {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) {m : SailM Unit}
    (hm : ∀ s, ExecInvW W sX s → SysRegTrapOrUndef s (m s)) :
    GT W sX E m := by
  intro s hs
  rcases hm s hs with ⟨u, hrun, hr, hm', ht⟩ | ⟨u, target, htarget, hrun, hr, hm', ht⟩
  · rw [hrun]
    refine ⟨by decide, ?_⟩
    simp only [IsExceptionTaken]
    exact weakOfInv (sI_same s u hr hm' ht hs)
  · rw [hrun]
    have hu : ExecInvW W sX u := sI_same s u hr hm' ht hs
    rcases htarget with rfl | ⟨rfl, he2⟩
    · exact g_trap1 ctx 24 (by decide) u hu
    · have he2X : SimdAccess.el2At sX.regs = true := by
        rw [← el2At_of_execInvW hs]; exact he2
      exact g_trap2 ctx he2X 24 (by decide) u hu


theorem gt_ite {W : Footprint} {sX : State} {E : State → Prop}
    (c : Prop) [Decidable c] {a b : SailM Unit}
    (ha : GT W sX E a) (hb : GT W sX E b) :
    GT W sX E (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha
  · simp only [hc, ↓reduceIte]; exact hb

end IsaWitness.ModelIface.Step.SysReg.Projected
