/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Access

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

/-- Both outcomes of the tail choice overwrite all 128 V bits.
A 64-bit operation clears bits 64 through 127. -/
theorem write_lanes {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) (j : Fin 32) :
    ((writeEnd d v s).regs._Z[j]).extractLsb' 0 128 =
      if d = j then v.zeroExtend 128 else (s.regs._Z[j]).extractLsb' 0 128 := by
  by_cases h : d = j
  · subst j
    have hc : 128 ≤ (if (activePlan s.regs).1 then lengthAt s.regs else 128) := by
      split
      · have low (vl : Int) (hv : ValidImplementedVectorLength vl) : 128 ≤ vl := by
          simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
        exact low _ (roundedLength_valid _ _)
      · decide
    simp [writeEnd, SimdReg.updateZ, SimdReg.updatedZValue_vlow, hc]
  · have hd : d.val ≠ j.val := fun he => h (Fin.ext he)
    simp [writeEnd, SimdReg.updateZ, h, hd]

end IsaWitness.Release.TwoRun.Simd
