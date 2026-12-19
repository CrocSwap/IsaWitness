/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePubDefs
public import IsaWitness.ModelIface.Step.TwoRun.CycleEnd.Defs

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- `cyclePub` plus the cycle end's reads. -/
@[expose] noncomputable def cyclePubE : List Loc :=
  cyclePub ++ endReads ++
    [.pstate .SS, .bBitVec_64 .MDCR_EL2, .bBitVec_32 ._HDCR, .field .ShouldAdvanceSS]

end IsaWitness.Release.TwoRun
