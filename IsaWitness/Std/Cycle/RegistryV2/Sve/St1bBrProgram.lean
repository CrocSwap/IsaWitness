/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.St1bBr.Choices

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def st1bBrProgram : Program st1bBr where
  Fields := St1bBr.Fields
  encode := St1bBr.encode
  cases := EodCases.cases St1bBr.body st1bBr.seeIndex []
  reads := Bytes.reads
  lawful := false
  writes := Bytes.storeWrites
  calls := Bytes.calls false
  choices := St1bBr.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
