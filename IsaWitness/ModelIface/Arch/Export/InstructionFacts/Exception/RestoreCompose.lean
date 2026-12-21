/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.RestoreCompose
set_option autoImplicit false

theorem restore_trans :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {B : List.{0} IsaWitness.Std.Loc},
      List.Pairwise.{0} IsaWitness.Std.Exception.Disj B →
        ∀ (a b c : ArmFull.Regs),
          Eq.{1} (IsaWitness.Std.Footprint.restore B a b) a →
            Eq.{1} (IsaWitness.Std.Footprint.restore B b c) b →
              Eq.{1} (IsaWitness.Std.Footprint.restore B a c) a :=
  @_root_.IsaWitness.Std.Exception.restore_trans

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.RestoreCompose
