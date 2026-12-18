/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineTagged
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineSys

/-! D2157 / D2473. A tagged twin violates the exact-address store premise on the warm path. -/
public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000

theorem taggedTwin :
    (Example.B1, 8) ∈ Example.e.stores ∧
    (cfgAt tagged Example.B1).any (fun c => c.tbi) ∧
    (el0Write? tagged Example.B1).any (fun p => p.1 == 0x22000) ∧
    el0ReadPA? tagged Example.B1 = some 0x22000 ∧
    el0ReadPA? tagged 0x0100000000100000#64 = some 0x22000 := by
  have hmem (s : State) : memOf (restoreTcr s) = memOf s := rfl
  have hm : memOf tagged = b := (hmem stA).trans mem
  unfold el0Write? el0ReadPA?
  rw [hm]
  decide +kernel

/-- The original A1 clause, stated with the exact byte interval so that this
negative control remains meaningful when the footprint convention changes. -/
theorem exactAliasFails :
    ¬ (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ j < 8, ∀ pa : Nat,
      el0ReadPA? tagged (Example.B1 + BitVec.ofNat 64 j) = some pa →
      el0ReadPA? tagged x = some pa →
      ∃ i < 8, x = Example.B1 + BitVec.ofNat 64 i) := by
  intro exactA1
  obtain ⟨_,_,_,plain,twin⟩ := taggedTwin
  obtain ⟨i,hi,he⟩ := exactA1 0x0100000000100000#64 (by decide) 0 (by decide) 0x22000 plain twin
  have h := congrArg BitVec.toNat he
  simp only [Example.B1,BitVec.toNat_add,BitVec.toNat_ofNat] at h
  omega

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
