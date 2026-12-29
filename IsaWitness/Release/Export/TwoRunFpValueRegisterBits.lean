/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunFpValueRegisters

/-! Small facts for instructions that write a double or a single into a vector register: the size bit, the low bits of a register, a merge question that is answered by no if FPCR.NEP is 0, and one lane of a conversion from a whole number. -/
@[expose] public section
noncomputable section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export IsaWitness.Std.Simd SimdUnscaledFromFixed
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The size bit selects the width of both operands. -/
def FpWidth.sz : FpWidth → BitVec 1 | .d => 1 | .s => 0

/-- The lower half of a vector register, in the bank and in the state. -/
theorem bank_low (s : State) (r : Fin 32) : (bank s r).extractLsb' 0 64 = (s.regs._Z[r]).extractLsb' 0 64 := by
  change ((s.regs._Z[r]).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)]

/-- With FPCR.NEP = 0 the question whether to merge is answered by no. The questions before it may have changed only FPSR and the count of the choices. -/
theorem merging (fpcr : BitVec 64) (nep : ArmFull.Functions._get_FPCRType_NEP fpcr = 0#1) (k : Bool → Prog) (m : State) :
    ∃ t : State, SameButFpsr m t ∧ (askMerging (fun _ => fpcr) k).run m = (k false).run t := by
  have off (full : Bool) (s : State) : mergeIfFull fpcr full s.regs = false := by
    simp only [mergeIfFull, nep]
    cases featureAt s.regs .FEAT_AFP <;> cases full <;> rfl
  unfold askMerging IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [IsaWitness.Std.Prog.run_test]
  split
  · obtain ⟨b, t, eq, tr⟩ := fullQuery (fun full => .test (fun s => mergeIfFull fpcr full s.regs) (k true) (k false)) m
    refine ⟨t, tr, eq.trans ?_⟩
    rw [IsaWitness.Std.Prog.run_test]
    change (if mergeIfFull fpcr b t.regs = true then (k true).run t else (k false).run t) = _
    rw [off]
    rfl
  · refine ⟨m, .refl m, ?_⟩
    rw [IsaWitness.Std.Prog.run_test]
    change (if mergeIfFull fpcr true m.regs = true then (k true).run m else (k false).run m) = _
    rw [off]
    rfl

/-- A number put into the low bits of an empty register. -/
theorem insertLow (fmt : Format) (y : BitVec fmt.bits) :
    IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits y = y.zeroExtend 128 := by
  rw [TwoRunVectorLane.put _ _ _ (by cases fmt <;> decide)]
  cases fmt <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [Format.bits, IsaWitness.ModelIface.SailEq.updateSubrange'_eq, hi]

/-- The whole number is its own first element. -/
theorem elementWhole (fmt : Format) (v : BitVec fmt.bits) :
    IsaWitness.Forms.Impl.VectorLanes.element v 0 fmt.bits = v := by
  have full {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  cases fmt <;> exact full v

/-- Convert the integer in the low bits of the source register with no fractional bits. -/
def fromVector (fmt : Format) (unsigned : Bool) (v : Bank) (n : BitVec 5) :=
  Convert.integerToFloatAt (real := Rat) fmt (SimdFromFixed.size fmt) unsigned
    (SimdFromFixed.widened fmt unsigned (readFloat fmt v n)) 0#64
    (Convert.zeroFraction (SimdFromFixed.size fmt))

/-- Run just the scalar lane with a cleared destination. -/
def oneLane (fmt : Format) (unsigned : Bool) (d : BitVec 5) (input : BitVec fmt.bits) :=
  SimdFromFixed.laneProgram (real := Rat) fmt (.scalar fmt) (SimdFromFixed.zeroFraction fmt)
    unsigned 0#64 input d.toFin 0#128

/-- Write the converted number and clear the remaining bits. -/
def vecFinish (fmt : Format) (d : BitVec 5) (v : BitVec fmt.bits) :=
  IsaWitness.Forms.Impl.SimdReg.writeV d.toFin fun _ =>
    IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits v

/-- One lane is the conversion, and then the write. -/
theorem oneLaneEq (fmt : Format) (unsigned : Bool) (d n : BitVec 5) (v : Bank) :
    oneLane fmt unsigned d (readFloat fmt v n) = (fromVector fmt unsigned v n).lower (vecFinish fmt d) := by
  change SimdFromFixed.stepProg (real := Rat) fmt (SimdFromFixed.zeroFraction fmt) unsigned
    0#64 (readFloat fmt v n) 0 (0#128) (fun final => IsaWitness.Forms.Impl.SimdReg.writeV d.toFin (fun _ => final)) = _
  unfold SimdFromFixed.stepProg
  rw [elementWhole fmt]
  rfl

end IsaWitness.Release.Export.FpValue
end
end
