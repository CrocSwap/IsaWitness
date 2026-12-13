/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenEL10
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenEL20
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenEL2

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Translate.IgpCongr

/-- D875: closes all three `OpenIgp` fields with no open assumptions. -/
instance openIgpFacts :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts where
  s1ttwParamsEL10 := s1ttwParamsEL10_wkeep
  s1ttwParamsEL20 := s1ttwParamsEL20_wkeep
  s1ttwParamsEL2 := s1ttwParamsEL2_wkeep

end IsaWitness.Std.Translate.IgpCongr
