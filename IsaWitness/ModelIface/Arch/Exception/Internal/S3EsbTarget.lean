/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import Lean
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3EsbStep

/-!
# S3 ESB: the physical SError target (`AArch64_PhysicalSErrorTarget`) at EL0
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.ModelIface.Arch.S3Esb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

/-- An unmasked physical SError targets EL2 only when EL2 is enabled. -/
theorem pq_target :
    PQ (fun r => (Register.PSTATE.get r).EL = EL0) (fun r v => v.1 = false → v.2 = EL2 →
      SimdAccess.el2At r = true) (AArch64_PhysicalSErrorTarget ()) := by
  refine pq_of_pr fun r0 hP => ?_
  unfold AArch64_PhysicalSErrorTarget
  dsimp only
  pq_run
  all_goals (
    apply pr_pure
    intro h1 h2
    first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | (cases hel : SimdAccess.el2At r0
         · exfalso
           have hh : SimdAccess.hostAt r0 = false := by simp [SimdAccess.hostAt, hel]
           subst_vars
           simp_all [EL0]
         · rfl))


/-! ## Unmasked at `PSTATE.A = 0` -/

theorem pq_and {α : Type} {P : Regs → Prop} {Q1 Q2 : Regs → α → Prop} {m : SailM α}
    (h1 : PQ P Q1 m) (h2 : PQ P Q2 m) : PQ P (fun r v => Q1 r v ∧ Q2 r v) m := fun s hs hP => by
  obtain ⟨v, t, e, f, q1⟩ := h1 s hs hP
  obtain ⟨v', t', e', _, q2⟩ := h2 s hs hP
  rw [e] at e'
  cases e'
  exact ⟨v, t, e, f, q1, q2⟩

theorem pq_mono {α : Type} {P P' : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    (hP : ∀ r, P' r → P r) (h : PQ P Q m) : PQ P' Q m := fun s hs hP' => h s hs (hP _ hP')

/-- At EL0 with `PSTATE.A = 0` the physical SError is unmasked. -/
theorem pq_target_unmasked :
    PQ (fun r => (Register.PSTATE.get r).EL = EL0 ∧ (Register.PSTATE.get r).A = 0#1)
      (fun _ v => v.1 = false ∧ v.2 ≠ EL0) (AArch64_PhysicalSErrorTarget ()) := by
  refine pq_of_pr fun r0 hP => ?_
  obtain ⟨hEL, hA⟩ := hP
  unfold AArch64_PhysicalSErrorTarget
  unfold IsSCTLR2EL1Enabled IsSCTLR2EL2Enabled EffectiveEA HaveDoubleFault2Ext HaveDoubleFaultExt
    IsHCRXEL2Enabled
  try unfold HaveFeatSCTLR2
  try unfold HaveFeatHCX
  try unfold HaveAArch64
  dsimp only
  pq_run
  all_goals try (apply pr_pure; exact ⟨rfl, by decide⟩)
  all_goals (
    apply pr_pure
    subst_vars
    simp_all (config := { decide := true }) [EL0]
    first
      | done
      | (cases hh : SimdAccess.hostAt r0 <;> simp_all; done)
      | (have hhe := host_el2 r0
         cases hel : SimdAccess.el2At r0 <;> cases hh : SimdAccess.hostAt r0 <;>
           cases hdf : featureAt r0 .FEAT_DoubleFault2 <;> simp_all [EL0]))



end

end IsaWitness.ModelIface.Arch.S3Esb
