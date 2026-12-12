/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Ptrue.Body
public import IsaWitness.Std.Forms.Sve.Ptrue.Footprint

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def ptrueProgram : Program ptrue where
  Fields := Ptrue.Fields
  encode := Ptrue.encode
  cases := EodCases.cases Ptrue.body ptrue.seeIndex []
  reads := Ptrue.reads
  lawful := false
  writes := Ptrue.writes
  calls := Ptrue.calls
  choices := Ptrue.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
