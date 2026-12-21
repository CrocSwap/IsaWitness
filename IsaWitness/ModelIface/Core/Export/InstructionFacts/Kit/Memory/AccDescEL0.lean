/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0144
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0

public noncomputable section
namespace IsaWitness.ModelIface.Core.Export.InstructionFacts.Kit.Memory.AccDescEL0
set_option autoImplicit false

theorem adDraw_pure :
    ∀ (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (t : IsaWitness.Std.State),
      Exists.{1} fun (v : ArmFull.AccessDescriptor) =>
        Eq.{1} (ArmFull.Functions.undefined_AccessDescriptor l Unit.unit t)
          (EStateM.Result.ok.{0} v t) :=
  @_root_.IsaWitness.Std.Mem.adDraw_pure

end IsaWitness.ModelIface.Core.Export.InstructionFacts.Kit.Memory.AccDescEL0
