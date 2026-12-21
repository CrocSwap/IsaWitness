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
public import ArmFull.Fn.M1095
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.UserDcZva.ZeroPhysV3Defs
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroLoopTyped

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroLoopTyped
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem zeroLoop_noDataV3_of_controls :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
      (regval va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
      (acc : ArmFull.AccessDescriptor) (size : Int) {c : IsaWitness.Std.Translate.Cfg},
      @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DCZero →
        ∀ (s t : IsaWitness.Std.State),
          IsaWitness.Std.Translate.Proof.DcScope
              (IsaWitness.Std.bumpState
                (@OfNat.ofNat.{0} Nat (nat_lit 1677) (instOfNatNat (nat_lit 1677))) s)
              va acc c →
            @Eq.{1} Bool
                (IsaWitness.Std.featureAt
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                  ArmFull.Feature.FEAT_MTE2)
                Bool.false →
              @Eq.{1} Bool
                  (IsaWitness.Std.featureAt
                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                    ArmFull.Feature.FEAT_TME)
                  Bool.false →
                @Eq.{1} Bool
                    (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs Bool
                      ArmFull.Register.__tlb_enabled
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
                    Bool.false →
                  @Eq.{1} Bool
                      (IsaWitness.Std.featureAt
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          s)
                        ArmFull.Feature.FEAT_RME)
                      Bool.false →
                    @Eq.{1} (Option.{0} ArmFull.Regime)
                        (@IsaWitness.Std.Translate.runVal ArmFull.Regime
                          (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0)
                          (IsaWitness.Std.bumpState
                            (@OfNat.ofNat.{0} Nat (nat_lit 1677) (instOfNatNat (nat_lit 1677))) s))
                        (@Option.some.{0} ArmFull.Regime ArmFull.Regime.Regime_EL20) →
                      @Eq.{1}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                          (ArmFull.Functions._get_MDSCR_EL1_Type_MDE
                            (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              ArmFull.Register.MDSCR_EL1
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull s)))
                          (BitVec.ofNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
                        @Eq.{1}
                            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                            (ArmFull.Functions._get_EDSCR_Type_HDE
                              (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs
                                (BitVec
                                  (@OfNat.ofNat.{0} Nat (nat_lit 32) (instOfNatNat (nat_lit 32))))
                                ArmFull.Register._EDSCR
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull s)))
                            (BitVec.ofNat
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                              (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
                          (∀ (ad : ArmFull.AddressDescriptor) (u : IsaWitness.Std.State),
                              @Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    ArmFull.AddressDescriptor)
                                  (ArmFull.Functions.AArch64_TranslateAddress va acc Bool.true size
                                    (IsaWitness.Std.bumpState
                                      (@OfNat.ofNat.{0} Nat (nat_lit 1677)
                                        (instOfNatNat (nat_lit 1677)))
                                      s))
                                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    ArmFull.AddressDescriptor ad u) →
                                ∀ (pa len : Nat) (v : Option.{0} Nat)
                                  (ak :
                                    Sail.ConcurrencyInterfaceV1.Access_kind
                                      (@Sail.ConcurrencyInterfaceV1.Arch.arch_ak
                                        ArmFull.instArch_armFull))
                                  (tag : Bool),
                                  @Membership.mem.{0, 0}
                                      (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull)
                                      (List.{0}
                                        (@Sail.ConcurrencyInterfaceV1.Event
                                          ArmFull.instArch_armFull))
                                      (@List.instMembership.{0}
                                        (@Sail.ConcurrencyInterfaceV1.Event
                                          ArmFull.instArch_armFull))
                                      (IsaWitness.Std.Leak.eventDelta
                                        (IsaWitness.Std.bumpState
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1677)
                                            (instOfNatNat (nat_lit 1677)))
                                          s)
                                        u)
                                      (@Sail.ConcurrencyInterfaceV1.Event.memRead
                                        ArmFull.instArch_armFull pa len v ak tag) →
                                    @Membership.mem.{0, 0} Nat (List.{0} Nat)
                                      (@List.instMembership.{0} Nat)
                                      (IsaWitness.Std.Translate.translate c
                                          (IsaWitness.Std.Translate.memOf
                                            (IsaWitness.Std.bumpState
                                              (@OfNat.ofNat.{0} Nat (nat_lit 1677)
                                                (instOfNatNat (nat_lit 1677)))
                                              s))
                                          (IsaWitness.Std.Translate.accessOf acc Bool.true)
                                          va).reads
                                      pa) →
                            @Eq.{1}
                                (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull)
                                  Unit)
                                (ArmFull.Functions.AArch64_DataMemZero regval va acc size s)
                                (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull)
                                  Unit Unit.unit t) →
                              And (IsaWitness.Std.Leak.EventsPrefixZva s t)
                                (And
                                  (@Eq.{1}
                                    (List.{0}
                                      (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                                    (IsaWitness.Std.Leak.dataVATraceV3
                                      (IsaWitness.Std.Leak.eventDelta s t))
                                    (@List.nil.{0}
                                      (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))
                                  (IsaWitness.Std.Leak.NoSveDataZva s t)) :=
  @_root_.IsaWitness.Std.Leak.zeroLoop_noDataV3_of_controls

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroLoopTyped
