/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0242
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePre

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Off.SpePre
set_option autoImplicit false

theorem spePre_quiet :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Off s →
        IsaWitness.Std.Debug.Quiet (ArmFull.Functions.SPEPreExecution Unit.unit) s Unit.unit :=
  @_root_.IsaWitness.Std.Debug.Off.spePre_quiet

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Off.SpePre
