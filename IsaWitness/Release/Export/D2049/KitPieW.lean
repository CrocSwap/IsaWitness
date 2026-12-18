/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitPie
/-!
# IsaWitness.Release.Export.D2049.KitPieW

D2049 joint witnesses for `KitPie`, at a NONZERO 4 KiB-aligned load base (`0xaaaad5a40000`, an
ASLR-style PIE base) with the signer image's extent (`0x480000`), so the base path is exercised.
-/
@[expose] public section
namespace IsaWitness.Release.Export.D2049.KitPieW
open IsaWitness.Release.Export.KitPie
set_option autoImplicit false

theorem w_atB_toNat : ∃ (b a : BitVec 64) (hi : Nat), LowImage b hi ∧ a.toNat ≤ hi :=
  ⟨0xaaaad5a40000#64, 0x2f17c8#64, 0x480000, by unfold LowImage; decide, by decide⟩

theorem w_atB_low : ∃ (b a : BitVec 64) (hi : Nat), LowImage b hi ∧ a.toNat < hi :=
  ⟨0xaaaad5a40000#64, 0x2f17c8#64, 0x480000, by unfold LowImage; decide, by decide⟩

theorem w_atB_bit55 : ∃ (b a : BitVec 64) (hi : Nat), LowImage b hi ∧ a.toNat < hi :=
  ⟨0xaaaad5a40000#64, 0x2f17c8#64, 0x480000, by unfold LowImage; decide, by decide⟩

theorem w_atB_ofNat_toNat :
    ∃ (b e : BitVec 64) (hi i : Nat), LowImage b hi ∧ e.toNat + i ≤ hi :=
  ⟨0xaaaad5a40000#64, 0x2f17c8#64, 0x480000, 124, by unfold LowImage; decide, by decide⟩

theorem w_regionB_atB : ∃ (_ : BitVec 64) (R : BitVec 64 → Prop) (y : BitVec 64), R y :=
  ⟨0xaaaad5a40000#64, fun pc => pc = 0x2f17c8#64, 0x2f17c8#64, rfl⟩

theorem w_pageOf_atB : ∃ (b : BitVec 64), Aligned b :=
  ⟨0xaaaad5a40000#64, by unfold Aligned; decide⟩

end IsaWitness.Release.Export.D2049.KitPieW
