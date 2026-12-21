/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0036
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEntryEpilogue

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEntryEpilogue
set_option autoImplicit false

theorem entry_epilogue_ready_at :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State} {el : BitVec (2 : Nat)}
      {rec : ArmFull.ExceptionRecord} {ret : BitVec (64 : Nat)} {off : Int},
      IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec ret off s
          t →
        Or (Eq.{1} el ArmFull.Functions.EL1)
            (Or (Eq.{1} el ArmFull.Functions.EL2) (Eq.{1} el ArmFull.Functions.EL3)) →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false →
            Eq.{1} (IsaWitness.Std.Regime.haveEL s.regs ArmFull.Functions.EL3) Bool.true →
              Eq.{1} (ArmFull.Functions._get_SCR_EL3_Type_NS (ArmFull.Register.SCR_EL3.get s.regs))
                  (BitVec.ofNat (1 : Nat) (1 : Nat)) →
                IsaWitness.Std.Regime.noAArch32Above s.regs →
                  Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
                    (Eq.{1} el ArmFull.Functions.EL2 →
                        Eq.{1} (IsaWitness.Std.SimdAccess.el2At s.regs) Bool.true) →
                      Eq.{1}
                          (ArmFull.Functions._get_MDSCR_EL1_Type_SS
                            (ArmFull.Register.MDSCR_EL1.get s.regs))
                          (BitVec.ofNat (1 : Nat) (0 : Nat)) →
                        Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
                          IsaWitness.Std.UserView.StepInt.CycleEpilogueReady t :=
  @_root_.IsaWitness.Std.UserView.entry_epilogue_ready_at

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEntryEpilogue
