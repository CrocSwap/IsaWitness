/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0036
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
set_option autoImplicit false

theorem cycleEndRouting_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      Iff (IsaWitness.Std.UserView.StepInt.CycleEndRouting s)
        (And (Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false)
          (And (Eq.{1} (IsaWitness.Std.Regime.haveEL s.regs ArmFull.Functions.EL3) Bool.true)
            (And
              (Eq.{1}
                (ArmFull.Functions._get_SCR_EL3_Type_NS (ArmFull.Register.SCR_EL3.get s.regs))
                (BitVec.ofNat (1 : Nat) (1 : Nat)))
              (And (IsaWitness.Std.Regime.noAArch32Above s.regs)
                (And
                  (Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true)
                  (And
                    (Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL2 →
                      Eq.{1} (IsaWitness.Std.SimdAccess.el2At s.regs) Bool.true)
                    (Eq.{1}
                      (ArmFull.Functions._get_MDSCR_EL1_Type_SS
                        (ArmFull.Register.MDSCR_EL1.get s.regs))
                      (BitVec.ofNat (1 : Nat) (0 : Nat))))))))) :=
  @_root_.IsaWitness.Std.UserView.cycleEndRouting_iff

theorem cycleEpilogueReady_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State),
      Iff (IsaWitness.Std.UserView.StepInt.CycleEpilogueReady s)
        (And (Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false)
          (Eq.{1} s.regs.ShouldAdvanceSS Bool.true →
            IsaWitness.Std.UserView.StepInt.CycleEndRouting s)) :=
  @_root_.IsaWitness.Std.UserView.cycleEpilogueReady_iff

theorem userEnd_ok_of_ready :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State},
      IsaWitness.Std.UserView.StepInt.CycleEpilogueReady s →
        Exists.{1}
          fun
            (t :
              Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
          Eq.{1} (IsaWitness.Std.UserView.StepInt.userEnd s) (EStateM.Result.ok.{0} Unit.unit t) :=
  @_root_.IsaWitness.Std.UserView.userEnd_ok_of_ready

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
