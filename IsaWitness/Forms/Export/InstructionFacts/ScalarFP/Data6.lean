/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.ScalarFP.Data6

public section
namespace IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6
export _root_.IsaWitness.Forms.Impl.Forms.ScalarFP
  (Fadd.exec Fsub.exec Fmul.exec Fdiv.exec Fmadd.exec
   NegatedArithmetic.mulProgram NegatedArithmetic.fusedProgram
   NegatedArithmetic.Fnmul.body NegatedArithmetic.Fmsub.body
   NegatedArithmetic.Fnmadd.body NegatedArithmetic.Fnmsub.body
   Precision.program Fcvt.body Fcvt.tail Convert.program Scvtf.body Ucvtf.body)
end IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6
