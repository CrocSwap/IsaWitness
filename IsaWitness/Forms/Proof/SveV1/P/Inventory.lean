/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.WhileloData

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false

structure BytePrograms where
  ldBr : Program .ld1bBr
  ldBi : Program .ld1bBi
  stBr : Program .st1bBr
  stBi : Program .st1bBi

def inventory (bytes : BytePrograms) : Inventory
  | .cntb => Cntb.program
  | .dup => Dup.program
  | .ptrue => Ptrue.program
  | .whilelo => Whilelo.program
  | .ld1bBr => bytes.ldBr
  | .ld1bBi => bytes.ldBi
  | .st1bBr => bytes.stBr
  | .st1bBi => bytes.stBi

end IsaWitness.Std.SveV1
