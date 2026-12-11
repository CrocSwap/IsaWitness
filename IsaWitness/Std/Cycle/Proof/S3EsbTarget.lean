/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import Lean
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.Run

public import IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep

/-!
# S3 ESB: the physical SError target (`AArch64_PhysicalSErrorTarget`) at EL0
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

variable {W : Footprint} {sX : IsaWitness.Std.State}


/-- An unmasked physical SError targets EL2 only when EL2 is enabled. -/
private theorem pq_target :
    PQ W sX (fun r => (Register.PSTATE.get r).EL = EL0) (fun r v => v.1 = false → v.2 = EL2 → SimdAccess.el2At r = true) (AArch64_PhysicalSErrorTarget ()) := by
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
           simp_all [EL0, EL1, EL2, EL3]
         · rfl))


/-! ## Unmasked at `PSTATE.A = 0` -/

private theorem pq_and {α : Type} {P : Regs → Prop} {Q1 Q2 : Regs → α → Prop} {m : SailM α}
    (h1 : PQ W sX P Q1 m) (h2 : PQ W sX P Q2 m) : PQ W sX P (fun r v => Q1 r v ∧ Q2 r v) m := fun s hs hP => by
  obtain ⟨v, t, e, f, q1⟩ := h1 s hs hP
  obtain ⟨v', t', e', _, q2⟩ := h2 s hs hP
  rw [e] at e'
  cases e'
  exact ⟨v, t, e, f, q1, q2⟩

private theorem pq_mono {α : Type} {P P' : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    (hP : ∀ r, P' r → P r) (h : PQ W sX P Q m) : PQ W sX P' Q m := fun s hs hP' => h s hs (hP _ hP')

/-- At EL0 with `PSTATE.A = 0` the physical SError is unmasked. -/
private theorem pq_target_unmasked :
    PQ W sX (fun r => (Register.PSTATE.get r).EL = EL0 ∧ (Register.PSTATE.get r).A = 0#1)
      (fun _ v => v.1 = false ∧ v.2 ≠ EL0) (AArch64_PhysicalSErrorTarget ()) := by
  refine pq_of_pr fun r0 hP => ?_
  obtain ⟨hEL, hA⟩ := hP
  unfold AArch64_PhysicalSErrorTarget
  unfold IsSCTLR2EL1Enabled IsSCTLR2EL2Enabled EffectiveEA HaveDoubleFault2Ext HaveDoubleFaultExt IsHCRXEL2Enabled
  try unfold HaveFeatSCTLR2
  try unfold HaveFeatHCX
  try unfold HaveAArch64
  dsimp only
  pq_run
  all_goals try (apply pr_pure; exact ⟨rfl, by decide⟩)
  all_goals (
    apply pr_pure
    subst_vars
    simp_all (config := { decide := true }) [EL0, EL1, EL2, EL3]
    first
      | done
      | (cases hh : SimdAccess.hostAt r0 <;> simp_all; done)
      | (have hhe := host_el2 r0
         cases hel : SimdAccess.el2At r0 <;> cases hh : SimdAccess.hostAt r0 <;>
           cases hdf : featureAt r0 .FEAT_DoubleFault2 <;> simp_all [EL0, EL1, EL2, EL3]))



end

end IsaWitness.Std.Cycle.Proof
