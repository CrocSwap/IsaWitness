/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0196
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.Walk.Regime.Defs
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Regime

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Walk.Regime
set_option autoImplicit false

theorem host0_fst :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.elIsInHost0 s))
        (IsaWitness.Std.Leak.WalkRegime.host0R s.regs) :=
  @_root_.IsaWitness.Std.Leak.WalkRegime.host0_fst

theorem runVal_regime :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false →
        Eq.{1}
          (IsaWitness.Std.Translate.runVal
            (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s)
          (IsaWitness.Std.Leak.WalkRegime.regimeV s.regs) :=
  @_root_.IsaWitness.Std.Leak.WalkRegime.runVal_regime

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Walk.Regime
