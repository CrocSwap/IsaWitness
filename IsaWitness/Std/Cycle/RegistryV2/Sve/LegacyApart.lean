/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
public import IsaWitness.Std.Cycle.AllForms
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle
set_option maxRecDepth 8192

/-- Most V1 rows conflict on the SVE group bits alone. For the remainder
(CNTD), check every new mask directly. -/
private theorem conflicts :
    allForms.all (fun f =>
      (f.value &&& 0x1e000000#32 != 0x04000000#32 &&& f.mask) ||
      patterns.all (fun p => f.value &&& p.descriptor.mask != p.descriptor.value &&& f.mask)) = true := by
  decide +kernel

private theorem groupBits :
    patterns.all (fun p => (p.descriptor.mask &&& 0x1e000000#32 == 0x1e000000#32) &&
      (p.descriptor.value &&& 0x1e000000#32 == 0x04000000#32)) = true := by
  decide +kernel

theorem legacy_apart {f : Form} (hf : f ∈ allForms) {p : Pattern model} (hp : p ∈ patterns)
    {w : BitVec 32} {floor : Int} (hm : matchesForm f w = true) (ha : p.active w floor) : False := by
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at hm
  have eq := hm.1
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp conflicts f hf) with h | h
  · have htag := List.all_eq_true.mp groupBits p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at htag
    obtain ⟨m, tag⟩ := htag
    rw [← ha.2, BitVec.and_assoc, m] at tag
    apply (bne_iff_ne.mp h)
    rw [← eq, ← tag, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm f.mask]
  · apply (bne_iff_ne.mp (List.all_eq_true.mp h p hp))
    rw [← eq, ← ha.2, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm f.mask]

end
end IsaWitness.Std.RegistryV2.Sve
