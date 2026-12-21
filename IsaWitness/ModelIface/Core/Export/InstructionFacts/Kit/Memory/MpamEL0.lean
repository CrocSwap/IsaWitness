/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0181
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamEL0

public noncomputable section
namespace IsaWitness.ModelIface.Core.Export.InstructionFacts.Kit.Memory.MpamEL0
set_option autoImplicit false

theorem el2_run :
    ∀ (r : ArmFull.Regs),
      IsaWitness.Std.Regime.noAArch32Above r →
        Eq.{1} (IsaWitness.Std.featureAt r ArmFull.Feature.FEAT_AA64EL0) Bool.true →
          ∀ (s : IsaWitness.Std.State),
            Eq.{1} s.regs r →
              Eq.{1} (ArmFull.Functions.EL2Enabled Unit.unit s)
                (EStateM.Result.ok.{0} (IsaWitness.Std.SimdAccess.el2At r)
                  (IsaWitness.Std.skipState (IsaWitness.Std.SimdAccess.el2Sites r) s)) :=
  @_root_.IsaWitness.Std.Mem.el2_run

end IsaWitness.ModelIface.Core.Export.InstructionFacts.Kit.Memory.MpamEL0
