/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Choices

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def ld1bBrProgram : Program ld1bBr where
  Fields := Ld1bBr.Fields
  encode := Ld1bBr.encode
  cases := EodCases.cases Ld1bBr.body ld1bBr.seeIndex []
  reads := Bytes.reads
  lawful := false
  writes := Bytes.loadWrites
  calls := Bytes.calls true
  choices := Ld1bBr.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
