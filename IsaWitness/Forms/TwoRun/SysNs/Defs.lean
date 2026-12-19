/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.LdstKit
set_option autoImplicit false

/-- `SPESampleSubclass`, the one entry of `sysReads` that only the SPE tail reads. -/
@[expose] def subclassLoc : Loc := .bBitVec_8 .SPESampleSubclass

/-- `sysReads` without `SPESampleSubclass`. -/
@[expose] def sysReadsNs : List Loc :=
  [.field .FeatureImpl, .field .SP_EL0, .field .TSTATE, .bBool .SPESampleInFlight] ++
    sys64.map Loc.bBitVec_64

end IsaWitness.Forms.TwoRun
