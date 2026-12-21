/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0181
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.SysRegNonFp

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3UserSysCallsT.SysRegNonFp
set_option autoImplicit false

theorem el2Enabled_run_u :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Regime.noAArch32Above s.regs →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
          Eq.{1} (ArmFull.Functions.EL2Enabled Unit.unit s)
            (EStateM.Result.ok.{0} (IsaWitness.Std.SimdAccess.el2At s.regs)
              (IsaWitness.Std.BtiStep.bumpsState (IsaWitness.Std.SimdAccess.el2Sites s.regs) s)) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.el2Enabled_run_u

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3UserSysCallsT.SysRegNonFp
