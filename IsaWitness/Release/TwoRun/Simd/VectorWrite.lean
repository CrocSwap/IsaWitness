/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SimdBank
public import IsaWitness.Release.TwoRun.Simd.VectorWriteCore

/-! Project the final Z register update onto the observable SIMD bank. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open Sail ArmFull IsaWitness.Std
set_option autoImplicit false

theorem writeBank {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    bank (writeEnd d v s) = put (bank s) (BitVec.ofNat 5 d.val) (v.zeroExtend 128) := by
  have hd : (BitVec.ofNat 5 d.val).toFin = d :=
    Fin.ext (Nat.mod_eq_of_lt d.isLt)
  funext j
  unfold bank put
  simp only [lanes, hd, eq_comm (a := d) (b := j)]

theorem writeBankRd {n : Nat} (rd : BitVec 5) (v : BitVec n) (s : State) :
    bank (writeEnd rd.toFin v s) = put (bank s) rd (v.zeroExtend 128) := by
  funext j
  unfold bank put
  simp only [lanes, eq_comm (a := rd.toFin) (b := j)]

end IsaWitness.Std.Simd
end
