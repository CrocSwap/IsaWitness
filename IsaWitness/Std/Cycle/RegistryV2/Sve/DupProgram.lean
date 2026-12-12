/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Dup.Body
public import IsaWitness.Std.Forms.Sve.Dup.Footprint

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def dupProgram : Program dup where
  Fields := Dup.Fields
  encode := Dup.encode
  cases := EodCases.cases Dup.body dup.seeIndex []
  reads := Dup.reads
  lawful := false
  writes := Dup.writes
  calls := Dup.calls
  choices := Dup.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
