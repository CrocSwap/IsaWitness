/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenInst

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.IgpCongr.OpenInst
set_option autoImplicit false

theorem openIgpFacts :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch],
      IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts :=
  @_root_.IsaWitness.Std.Translate.IgpCongr.openIgpFacts

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.IgpCongr.OpenInst
