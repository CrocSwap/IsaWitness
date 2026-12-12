/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Cycle.AllForms.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std.Cycle
namespace Bridge

theorem udf (real : Type) [SailReal real] (w : BitVec 32) (see : Int)
    (hm : matchesForm .udf_perm_undef_aarch64_instrs_udf w = true)
    (lt : see < 1017) :
    choose real w see (select w) = some (1017, reservedAction w) := by
  have mask : w &&& 0xffff0000#32 = 0#32 := by
    change ((w &&& 0xffff0000#32 == 0#32) && true) = true at hm
    exact eq_of_beq (Bool.and_eq_true_iff.mp hm).1
  have hi : w.extractLsb' 16 16 = 0#16 :=
    Decode.sliceOfMask (lo := 16) (len := 16) mask (by rfl)
  have top : w.extractLsb' 31 1 = 0#1 :=
    Decode.sliceOfMask (lo := 31) (len := 1) mask (by rfl)
  have group : w.extractLsb' 25 4 = 0#4 :=
    Decode.sliceOfMask (lo := 25) (len := 4) mask (by rfl)
  have tag : select w = .reserved := by
    unfold select
    rw [top, group]
    rfl
  have below : (see <b 1017) = true := decide_eq_true lt
  rw [tag, choose]
  simp only [reservedHit, hi, beq_self_eq_true, below, Bool.and_self, ↓reduceIte]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
