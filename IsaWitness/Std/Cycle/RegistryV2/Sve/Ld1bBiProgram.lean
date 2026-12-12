/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Choices

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def ld1bBiProgram : Program ld1bBi where
  Fields := Ld1bBi.Fields
  encode := Ld1bBi.encode
  cases := EodCases.cases Ld1bBi.body ld1bBi.seeIndex []
  reads := Bytes.reads
  lawful := false
  writes := Bytes.loadWrites
  calls := Bytes.calls true
  choices := Ld1bBi.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
