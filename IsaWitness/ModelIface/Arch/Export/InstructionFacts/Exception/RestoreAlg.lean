/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.RestoreAlg
set_option autoImplicit false

theorem restore_self :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (fp : List.{0} IsaWitness.Std.Loc)
      (a : ArmFull.Regs), Eq.{1} (IsaWitness.Std.Footprint.restore fp a a) a :=
  @_root_.IsaWitness.Std.Exception.restore_self

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.RestoreAlg
