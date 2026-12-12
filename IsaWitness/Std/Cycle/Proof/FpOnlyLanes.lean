/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpEffectsPrefix
public import IsaWitness.Std.Cycle.Proof.AccessOrdering
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Cycle.Proof.FpOnlyNegated

/-! # FpOnlyLanes: lane traversal keeps `FpStop`

Generic kit for SIMD FP forms: draws, the `RangeTransfer` lane loop, and the standard
FP lane step `peek fpcr (m fpcr).lower k` with `FpOnly` effects. Final vector writes: `FpStop.writeV`
(EffectsTerminal); merging: `FpStop.merging` (FpOnlyNegated). Combine with
`formExitFP_checkAdvSimd_fpStop` (AccessOrdering) for the form exit. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace FpStop

theorem done : FpStop .done := by
  intro x s _ e t hr
  simp [Prog.run, pure, EStateM.pure] at hr

theorem setDone {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} :
    FpStop (.setRegs g fp fr .done) := by
  intro x s _ e t hr
  rw [Prog.run_setRegs] at hr
  simp [Prog.run, pure, EStateM.pure] at hr

theorem choose {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (hd : d.Safe)
    (h : ∀ v, FpStop (k v)) : FpStop (.choose site d k) := by
  intro x s hs e t hr
  obtain ⟨v, hv⟩ := undef_pure d hd (nextLabel site s) (bumpState site s)
  rw [Prog.run_choose, hv] at hr
  exact h v (s := bumpState site s) (execW_same (s := s) rfl rfl rfl hs) hr

/-- Abstract lane induction. -/
theorem rangeTransfer {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, FpStop (k v)) → FpStop (step i a k))
    (finish : ∀ a, FpStop (next a)) : FpStop (RangeTransfer.program count step accum next) :=
  RangeTransfer.program_property FpStop count step accum next each finish

/-- The standard FP lane step: read FPCR, run FP-only effects, continue. -/
theorem fpLane {γ α : Type} (f : Regs → γ) (m : γ → Effects α) (hm : ∀ c, FpOnly (m c))
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (.peek f fun c => (m c).lower k) :=
  FpStop.peek fun c => FpOnly.lower (hm c) hk

end FpStop

end
end IsaWitness.Std.Cycle.Proof
