/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Forms.Sve.Cntb.Defs
public import IsaWitness.Std.Kit.UserView.Liftable.Defs

@[expose] public section
namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

noncomputable def cntbProgram : Program cntb where
  Fields := Cntb.Fields
  encode := Cntb.encode
  cases := EodCases.cases Cntb.body cntb.seeIndex []
  reads := Cntb.reads
  lawful := false
  writes := UserView.userLocs ++ [Loc.bInt .SEE]
  calls := [.branchTargetException, .fpAccessTrap, .takeException]
  choices := [721, 137, 6]
  raises := true
  raiseKinds := [.undefined, .exceptionTaken, .unpredictable]
  invisible := []

end IsaWitness.Std.RegistryV2.Sve
end
