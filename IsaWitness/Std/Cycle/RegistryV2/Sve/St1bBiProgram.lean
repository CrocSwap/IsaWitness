/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.St1bBi.Choices

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def st1bBiProgram : Program st1bBi where
  Fields := St1bBi.Fields
  encode := St1bBi.encode
  cases := EodCases.cases St1bBi.body st1bBi.seeIndex []
  reads := Bytes.reads
  lawful := false
  writes := Bytes.storeWrites
  calls := Bytes.calls false
  choices := St1bBi.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
