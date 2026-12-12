/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
public import IsaWitness.Std.Forms.Sve.Whilelo.Footprint

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def whileloProgram : Program whilelo where
  Fields := Whilelo.Fields
  encode := Whilelo.encode
  cases := EodCases.cases Whilelo.body whilelo.seeIndex []
  reads := Whilelo.reads
  lawful := false
  writes := Whilelo.writes
  calls := Whilelo.calls
  choices := Whilelo.choices
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
