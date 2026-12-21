/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_1
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0024
public import ArmFull.Fn.M0042
public import ArmFull.Fn.M0196
public import ArmFull.Fn.M0882
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.WalkEventV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address
set_option autoImplicit false

theorem translateAddress_walkEventV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (va : BitVec (64 : Nat))
      (acc : ArmFull.AccessDescriptor) (aligned : Bool) (size : Int),
      Eq.{1} acc.el ArmFull.Functions.EL0 →
        ∀ (s u : IsaWitness.Std.State) (ad : ArmFull.AddressDescriptor),
          Eq.{1} (ArmFull.Register.__tlb_enabled.get s.regs) Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false →
              Eq.{1}
                  (IsaWitness.Std.Translate.runVal
                    (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s)
                  (Option.some.{0} ArmFull.Regime.Regime_EL20) →
                Eq.{1}
                    (ArmFull.Functions._get_MDSCR_EL1_Type_MDE
                      (ArmFull.Register.MDSCR_EL1.get s.regs))
                    (BitVec.ofNat (1 : Nat) (0 : Nat)) →
                  Eq.{1}
                      (ArmFull.Functions._get_EDSCR_Type_HDE (ArmFull.Register._EDSCR.get s.regs))
                      (BitVec.ofNat (1 : Nat) (0 : Nat)) →
                    Eq.{1} (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size s)
                        (EStateM.Result.ok.{0} ad u) →
                      And (IsaWitness.Std.Leak.EventsPrefix s u)
                        (∀ (e : Sail.ConcurrencyInterfaceV1.Event),
                          Membership.mem.{0, 0} (IsaWitness.Std.Leak.eventDelta s u) e →
                            IsaWitness.Std.Leak.WalkEventV3 e) :=
  @_root_.IsaWitness.Std.Leak.translateAddress_walkEventV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address
