/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Memory-model feature atoms (v2.5)

The features the weak-memory interpretation conditions on (wmm-1's list), as model `Feature`s; each
atom is
`featureAt r f`. HA/HD are both `FEAT_HAFDBS` (the TCR HA/HD bits select them); DS is `FEAT_LPA2`;
CnP is
`FEAT_TTCNP`; NV/NV1 are `FEAT_NV` / `FEAT_NV2`. MTX and PnCH have no feature constant in the frozen
model.
-/

open ArmFull

namespace IsaWitness.Std.Obs

omit hMF in
def wmmFeatures : List Feature :=
  [.FEAT_HAFDBS, .FEAT_HAFT, .FEAT_LPA, .FEAT_LPA2, .FEAT_D128, .FEAT_TCR2, .FEAT_S1PIE,
      .FEAT_S2PIE, .FEAT_S1POE,
   .FEAT_S2POE, .FEAT_AIE, .FEAT_THE, .FEAT_GCS, .FEAT_MTE, .FEAT_MTE2, .FEAT_MEC, .FEAT_TTCNP,
       .FEAT_XS, .FEAT_RME,
   .FEAT_NV, .FEAT_NV2, .FEAT_BBM]

end IsaWitness.Std.Obs
