/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPair

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.PairReadScopeAF
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.PairReadScopeAF
  (isSome_applyUpdate_mono readDesc_applyUpdate_ne)

theorem mappedByte : ∃ (_ : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (_ : Option LeafUpdate) (x : Nat), (m.get? x).isSome = true := by
  refine ⟨false, start.mem, some ⟨0x3000, 0x20743, 0x207c3⟩, 0x3000, ?_⟩
  rw [start_get]
  decide +kernel

theorem distinctDescriptors : ∃ (_ : Bool) (_ : Bool) (_ : State) (u : LeafUpdate) (a : Nat),
    a % 8 = 0 ∧ u.addr % 8 = 0 ∧ a ≠ u.addr :=
  ⟨false, false, start, ⟨0x3000, 0x20743, 0x207c3⟩, 0x2000, rfl, rfl, by decide⟩

export _root_.IsaWitness.Release.TwoRun.PairReadScopeAF (isSome_applyUpdate_iff)

open IsaWitness.Release.TwoRun.PairReadScopeAF
export _root_.IsaWitness.Release.TwoRun.PairReadScopeAF
  (afStep_refl translate_corr translate_reads_eq10)

theorem descriptorBits : ∃ (c : Cfg) (m m' : PhysMem) (_ : Access) (_ : BitVec 64),
    ∀ a, a % 8 = 0 → Bits10 (readDesc m' c.ee a).toNat (readDesc m c.ee a).toNat :=
  ⟨config, memOf start, memOf start, accessOf loadAcc true, 0, fun _ _ _ _ => rfl⟩

theorem readAlternative : ∃ (c : Cfg) (s t : State) (acc : Access) (va : BitVec 64),
    c.ha = true ∧ acc.write = false ∧ AFStep c.ee s t ∧
    ∃ alt, alt ∈ (translate c (memOf t) acc va).alts := by
  obtain ⟨alt, ha, _⟩ := Load.readExists
  exact ⟨config, Load.start16, Load.start16, accessOf loadAcc true, 0, by decide +kernel,
    rfl, afStep_refl _ _, alt, ha⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.PairReadScopeAF
