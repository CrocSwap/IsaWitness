/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserZero
public import IsaWitness.ModelIface.Step.Export.UserZeroEvent
import IsaWitness.Release.Instruction.Effects.ZeroExample

/-!
# [X] User Lane L2 Release V3ZeroData exports (D1043, M6)

Combines `IsaWitness.Cycle.Export.UserZero` and `IsaWitness.ModelIface.Step.Export.UserZeroEvent`.
-/

namespace IsaWitness.Release.Export.UserZero
set_option autoImplicit false

public section
export IsaWitness.Cycle.Export.UserZero (
  ZeroImage
  ZeroImage.start
  ZeroImage.write
  ZeroImage.interval
  WalkBytesKept
  CodeBytesKept
  WalkBytesKept.of_zero
  CodeBytesKept.of_zero
  zeroReadAcc
  zero_visible_pa_and_outside
)
export IsaWitness.ModelIface.Step.Export.UserZeroEvent (
  accKind_dcZero_not_sve
  sveDataEvent_dcZero_write
  sveDataEvent_dcZero_read
  sveDataEvent_dcZero_request
)

open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Instruction.Effects

theorem occupiedWalk :
    ∃ (s t : State) (base : BitVec 56) (n : Nat) (va : BitVec 64)
        (acc : AccessDescriptor) (c : Translate.Cfg), ZeroImage base n s t ∧
      ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
        ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat := by
  obtain ⟨s, t, acc, c, _, z, reads, _⟩ := clearNextByte
  refine ⟨s, t, _, _, s.regs._PC, acc, c, z, ?_⟩
  rw [reads]
  decide +kernel

theorem occupiedCode :
    ∃ (s t : State) (base : BitVec 56) (n : Nat)
        (acc : AccessDescriptor) (c : Translate.Cfg), ZeroImage base n s t ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat := by
  obtain ⟨s, t, acc, c, _, z, _, _, ok⟩ := clearNextByte
  refine ⟨s, t, _, _, acc, c, z, ?_⟩
  intro alt ha pa a g p h
  have chk := List.all_eq_true.mp ok alt ha
  unfold IsaWitness.ModelIface.Step.Leak.L3A.Mapped.okAt at chk
  rw [h] at chk
  have heq : pa = 0x20000 := by simpa using (Bool.and_eq_true_iff.mp chk).1
  subst pa
  decide +kernel

end

end IsaWitness.Release.Export.UserZero
