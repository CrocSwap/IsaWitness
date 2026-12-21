/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0225
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Off.Pmu
set_option autoImplicit false

theorem pmu_quiet :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Off s →
        IsaWitness.Std.Debug.UserCtx s →
          ∀ (ev : BitVec (16 : Nat)),
            IsaWitness.Std.Debug.Quiet (ArmFull.Functions.PMUEvent ev) s Unit.unit :=
  @_root_.IsaWitness.Std.Debug.Off.pmu_quiet

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Off.Pmu
