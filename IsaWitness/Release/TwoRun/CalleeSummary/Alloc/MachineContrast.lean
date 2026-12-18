/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineAlias
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineSys

/-! D2157 / D2473. A tagged twin violates the exact-address store premise on the warm path. -/
public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Export.KitMem
set_option autoImplicit false
set_option maxRecDepth 20000

theorem tbi0 :
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get tagged.regs) =
      1#1 := by decide +kernel

theorem taggedTwin :
    (Example.B1, 8) ∈ Example.e.stores ∧
    (cfgAt tagged Example.B1).any (fun c => c.tbi) ∧
    (el0Write? tagged Example.B1).any (fun p => p.1 == 0x22000) ∧
    el0ReadPA? tagged Example.B1 = some 0x22000 ∧
    el0ReadPA? tagged 0x0100000000100000#64 = some 0x22000 := by
  have hm : memOf tagged = b := mem
  unfold el0Write? el0ReadPA?
  rw [hm]
  decide +kernel

/-- Any readable low alias outside the exact range contradicts the old A1 clause.
The byte index certifies a nonempty store. A tagged twin is one such alias when the
entire store lies in the untagged address range. -/
theorem aliasOutsideExact {s : State} {va twin : BitVec 64} {n j pa : Nat}
    (hj : j < n) (low : twin.getLsbD 55 = false) (out : ¬ InFootX va n twin)
    (plain : el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa)
    (alias : el0ReadPA? s twin = some pa) :
    ¬ (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ k < n, ∀ p : Nat,
      el0ReadPA? s (va + BitVec.ofNat 64 k) = some p →
      el0ReadPA? s x = some p → InFootX va n x) :=
  fun h => out (h twin low j hj pa plain alias)

/-- The old frame fails whenever a byte in an untagged range and a nonzero-tag
low address read the same physical byte. -/
theorem noExactFrame {s : State} {va twin : BitVec 64} {n j pa : Nat}
    (bound : va.toNat + n ≤ 2^55) (hj : j < n)
    (low : twin.getLsbD 55 = false) (tag : 2^56 ≤ twin.toNat)
    (plain : el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa)
    (alias : el0ReadPA? s twin = some pa) : ¬ WriteNoAliasX s va n := by
  intro h
  refine aliasOutsideExact hj low ?_ plain alias h.1
  rintro ⟨i, hi, he⟩
  rw [he, BitVec.toNat_add, BitVec.toNat_ofNat] at tag
  omega

theorem exactAliasFails :
    ¬ (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ j < 8, ∀ pa : Nat,
      el0ReadPA? tagged (Example.B1 + BitVec.ofNat 64 j) = some pa →
      el0ReadPA? tagged x = some pa → InFootX Example.B1 8 x) := by
  obtain ⟨_, _, _, plain, twin⟩ := taggedTwin
  exact aliasOutsideExact (j := 0) (by decide) (by decide) (by unfold InFootX; decide)
    plain twin

theorem old_noAlias_false : ¬ WriteNoAliasX tagged Example.B1 8 :=
  noExactFrame (j := 0) (twin := 0x0100000000100000#64) (by decide) (by decide)
    (by decide) (by decide) taggedTwin.2.2.2.1 taggedTwin.2.2.2.2

/-- D2157. One store and the same TBI-enabled machine distinguish the two frames. -/
theorem aliasContrast :
    WriteNoAlias tagged Example.B1 8 ∧ ¬ WriteNoAliasX tagged Example.B1 8 := by
  have h := wnaTagged _ taggedTwin.1
  rw [reset] at h
  exact ⟨h, old_noAlias_false⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
