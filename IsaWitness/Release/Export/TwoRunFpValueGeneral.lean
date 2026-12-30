/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.TwoRunFpValueRegisterBits

/-! These facts cover general registers and vector writeback for conversions with singles and doubles.
They hold for any FPCR. `intEnd` says that only the general register changes. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

open IsaWitness.Std

/-- Read zero from register 31 and otherwise read the requested number of low bits. -/
def intSrc (size : Convert.IntSize) (g : Vector (BitVec 64) 31) (n : BitVec 5) : BitVec size.bits :=
  match size with
  | .word => if n.toNat = 31 then 0 else (g[n.toNat]?.getD 0).extractLsb 31 0
  | .doubleword => if n.toNat = 31 then 0 else g[n.toNat]?.getD 0

/-- The integer source in the conversion is the value read from the general registers. -/
theorem readIntSrc (size : Convert.IntSize) (n : BitVec 5) (r : ArmFull.Regs) :
    Convert.readInt size n r = intSrc size r.gpr n := by cases size <;> rfl

/-- Inserting a whole element into a register of its own width gives that element. -/
theorem insertWhole (fmt : Format) (v : BitVec fmt.bits) :
    IsaWitness.Forms.Impl.VectorLanes.insert (0 : BitVec fmt.bits) 0 fmt.bits v = v := by
  cases fmt
  case' half => change (~~~(BitVec.zeroExtend 16 (BitVec.allOnes (15 - 0 + 1)) <<< 0) &&& 0#16) ||| (BitVec.zeroExtend 16 v <<< 0) = _
  case' single => change (~~~(BitVec.zeroExtend 32 (BitVec.allOnes (31 - 0 + 1)) <<< 0) &&& 0#32) ||| (BitVec.zeroExtend 32 v <<< 0) = _
  case' double => change (~~~(BitVec.zeroExtend 64 (BitVec.allOnes (63 - 0 + 1)) <<< 0) &&& 0#64) ||| (BitVec.zeroExtend 64 v <<< 0) = _
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp
    try omega

/-- With merging off, conversion writes the result directly to the vector register. -/
theorem convertEnd (fmt : Format) (d : Fin 32) (v : BitVec fmt.bits) :
    Convert.writeback fmt d false 0 v = IsaWitness.Forms.Impl.SimdReg.writeV d (fun _ => v) := by
  unfold Convert.writeback
  simp only [Bool.false_eq_true, ↓reduceIte, insertWhole fmt]

/-- Discard a write to register 31 and zero extend every other result to 64 bits. -/
def setInt {w : Nat} (g : Vector (BitVec 64) 31) (d : BitVec 5) (v : BitVec w) :=
  if d.toNat = 31 then g else g.setIfInBounds d.toNat (v.zeroExtend 64)

/-- Writing the converted integer changes only the selected general register. -/
theorem intEnd (size : Convert.IntSize) (d : BitVec 5) (v : BitVec size.bits) (t : State) :
    (ToInt.writeback size d v).run t =
      .ok () { t with regs := { t.regs with gpr := setInt t.regs.gpr d v } } := by
  have hw : (ToInt.writeback size d v).run t =
      .ok () { t with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d (v.zeroExtend 64) t.regs } := by
    cases size <;> rfl
  rw [hw]
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 setInt
  split <;> rfl

end IsaWitness.Release.Export.FpValue
end
