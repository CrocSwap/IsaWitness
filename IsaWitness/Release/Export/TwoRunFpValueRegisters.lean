/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunFpValueRun
public import IsaWitness.Release.Export.TwoRunSimdGate

/-! The double or single in the low bits of a vector register, as a function of the 32 vector registers. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
/-- The double in the low 64 bits of vector register `r`. -/
def readDouble (v : Bank) (r : BitVec 5) : BitVec 64 := (read v r).extractLsb' 0 64
/-- The model reads the same 64 bits. -/
theorem readDouble_eq (s : State) (r : BitVec 5) : IsaWitness.Forms.Impl.SimdReg.readV r.toFin 64 s.regs = readDouble (bank s) r := by
  change (s.regs._Z[r.toFin]).extractLsb' 0 64 = ((s.regs._Z[r.toFin]).extractLsb' 0 128).extractLsb' 0 64
  simp

/-- Without a branch target fault, the check at the end of decoding changes nothing. -/
theorem eodRun (b : Bool) (p : Prog) (m : State) (fault : IsaWitness.Std.btiFault m = false) : (IsaWitness.Forms.Impl.EodCases.eodW b p).run m = p.run m := by
  cases b
  · rfl
  · simp only [IsaWitness.Forms.Impl.EodCases.eodW, ↓reduceIte, IsaWitness.Std.Prog.run_test, fault, Bool.false_eq_true]

/-- The number of format `fmt` in the low bits of vector register `n`. -/
def readFloat (fmt : Format) (v : Bank) (n : BitVec 5) : BitVec fmt.bits :=
  (read v n).extractLsb' 0 fmt.bits

/-- The model reads the same bits. -/
theorem readFloat_eq (fmt : Format) (s : State) (r : BitVec 5) :
    IsaWitness.Forms.Impl.SimdReg.readV r.toFin fmt.bits s.regs = readFloat fmt (bank s) r := by
  cases fmt <;> change (s.regs._Z[r.toFin]).extractLsb' 0 _ =
    ((s.regs._Z[r.toFin]).extractLsb' 0 128).extractLsb' 0 _ <;> simp

/-- Double or single. -/
inductive FpWidth where | d | s
def FpWidth.fmt : FpWidth → Format | .d => .double | .s => .single
/-- The field `ftype` of the instruction. -/
def FpWidth.code : FpWidth → BitVec 2 | .d => 1 | .s => 0

end IsaWitness.Release.Export.FpValue
end
