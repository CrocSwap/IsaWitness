/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryIesbObserved
set_option autoImplicit false

theorem takeException_observed :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch],
      IsaWitness.Std.Exception.Iesb.TakeExceptionObserved IsaWitness.Std.Exception.Iesb.entrySub :=
  @_root_.IsaWitness.Std.Exception.Iesb.takeException_observed

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.EntryIesbObserved
