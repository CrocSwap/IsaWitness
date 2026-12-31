/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! The FmovImmediate body writes repeated bits for nonreserved fields. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open VectorLogical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- Vector FMOV repeats the mode-15 expansion at the selected width. -/
def fmovImmBits (x : FmovImmediate.Fields) : BitVec (dataSize (x.q == 1#1)) :=
  Imm.repeatImm (x.q == 1#1) (expanded x.op 15 (FmovImmediate.byte x))

/-- Nonreserved vector FMOV performs the expansion draws and end of decode before the vector write. -/
theorem fmovImm_program (real : Type) [SailReal real] (bti : Bool) (x : FmovImmediate.Fields)
    (h : reserved x.op x.q = false) :
    FmovImmediate.body real bti x = Prog.bump 4285
      (IsaWitness.Forms.Impl.BtiStep.bumps expansionSites
        (IsaWitness.Forms.Impl.EodCases.eodW bti
          (IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin (fun _ => fmovImmBits x)))) := by
  simp only [FmovImmediate.body, fullProgram, h, Bool.false_eq_true, ↓reduceIte]
  rfl

end IsaWitness.Release.Export.TwoRunSimdSteps
end
