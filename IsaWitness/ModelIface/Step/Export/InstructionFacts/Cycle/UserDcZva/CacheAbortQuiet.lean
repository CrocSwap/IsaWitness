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
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.CacheAbortQuiet

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheAbortQuiet
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem cache_abort_quiet :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {x u t : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} {size : Int}
      {ad : ArmFull.AddressDescriptor} {e : ArmFull.exception},
      Or (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DC)
          (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_IC) →
        @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) acc.el
            ArmFull.Functions.EL0 →
          IsaWitness.Std.Cycle.DataMemoryBacked x →
            @Eq.{1} (Option.{0} IsaWitness.Std.Translate.Cfg) (IsaWitness.Std.Translate.cfgAt x va)
                (@Option.some.{0} IsaWitness.Std.Translate.Cfg c) →
              @Eq.{1} Bool
                  (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs Bool
                    ArmFull.Register.__tlb_enabled
                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x))
                  Bool.false →
                @Eq.{1} Bool
                    (IsaWitness.Std.featureAt
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x)
                      ArmFull.Feature.FEAT_RME)
                    Bool.false →
                  @Eq.{1} (Option.{0} ArmFull.Regime)
                      (@IsaWitness.Std.Translate.runVal ArmFull.Regime
                        (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) x)
                      (@Option.some.{0} ArmFull.Regime ArmFull.Regime.Regime_EL20) →
                    @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                        (ArmFull.Functions._get_MDSCR_EL1_Type_MDE
                          (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            ArmFull.Register.MDSCR_EL1
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull x)))
                        (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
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
                                ArmFull.instArch_armFull x)))
                          (BitVec.ofNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
                        @Eq.{1}
                            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              ArmFull.AddressDescriptor)
                            (ArmFull.Functions.AArch64_TranslateAddress va acc Bool.true size x)
                            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              ArmFull.AddressDescriptor ad u) →
                          @Eq.{1} ArmFull.Regs
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull u)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull x) →
                            (∀ (pa len : Nat) (v : Option.{0} Nat)
                                (k :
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
                                    (IsaWitness.Std.Leak.eventDelta x u)
                                    (@Sail.ConcurrencyInterfaceV1.Event.memRead
                                      ArmFull.instArch_armFull pa len v k tag) →
                                  @Membership.mem.{0, 0} Nat (List.{0} Nat)
                                    (@List.instMembership.{0} Nat)
                                    (IsaWitness.Std.Translate.translate c
                                        (IsaWitness.Std.Translate.memOf x)
                                        (IsaWitness.Std.Translate.accessOf acc Bool.true) va).reads
                                    pa) →
                              IsaWitness.Std.UserView.CycleExecReady x →
                                IsaWitness.Std.Exception.EntryLivenessConfig
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull x) →
                                  @Eq.{1} Bool
                                      (IsaWitness.Std.featureAt
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull x)
                                        ArmFull.Feature.FEAT_TME)
                                      Bool.false →
                                    @Eq.{1} Bool
                                        (IsaWitness.Std.featureAt
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull x)
                                          ArmFull.Feature.FEAT_NV2)
                                        Bool.false →
                                      IsaWitness.Std.Exception.TranslationFaultShape ad.fault →
                                        @Eq.{1} Bool
                                            (@BEq.beq.{0} ArmFull.AccessType
                                              ArmFull.instBEqAccessType ad.fault.access.acctype
                                              ArmFull.AccessType.AccessType_IFETCH)
                                            Bool.false →
                                          @Eq.{1}
                                              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                Unit)
                                              (ArmFull.Functions.AArch64_Abort va ad.fault u)
                                              (@EStateM.Result.error.{0}
                                                (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                Unit (@Sail.Error.User ArmFull.exception e) t) →
                                            And (IsaWitness.Std.Leak.EventsPrefix x t)
                                              (And (IsaWitness.Std.Leak.NoSveData x t)
                                                (@Eq.{1}
                                                  (List.{0}
                                                    (Prod.{0, 0} (Option.{0} Nat)
                                                      (Prod.{0, 0} Nat Bool)))
                                                  (IsaWitness.Std.Leak.dataVATraceV3
                                                    (IsaWitness.Std.Leak.eventDelta x t))
                                                  (@List.nil.{0}
                                                    (Prod.{0, 0} (Option.{0} Nat)
                                                      (Prod.{0, 0} Nat Bool))))) :=
  @_root_.IsaWitness.Std.Leak.cache_abort_quiet

theorem dataAbort_noDataV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] {x u t : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {fault : ArmFull.FaultRecord} {e : ArmFull.exception},
      IsaWitness.Std.UserView.CycleExecReady x →
        IsaWitness.Std.Exception.EntryLivenessConfig
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x) →
          @Eq.{1} Bool
              (IsaWitness.Std.featureAt
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x)
                ArmFull.Feature.FEAT_TME)
              Bool.false →
            @Eq.{1} Bool
                (IsaWitness.Std.featureAt
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x)
                  ArmFull.Feature.FEAT_NV2)
                Bool.false →
              @Eq.{1} ArmFull.Regs
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull u)
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull x) →
                IsaWitness.Std.Exception.TranslationFaultShape fault →
                  @Eq.{1} Bool
                      (@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType
                        fault.access.acctype ArmFull.AccessType.AccessType_IFETCH)
                      Bool.false →
                    @Eq.{1}
                        (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            ArmFull.instArch_armFull)
                          Unit)
                        (ArmFull.Functions.AArch64_Abort va fault u)
                        (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            ArmFull.instArch_armFull)
                          Unit (@Sail.Error.User ArmFull.exception e) t) →
                      And (IsaWitness.Std.Leak.EventsPrefix u t)
                        (And (IsaWitness.Std.Leak.NoSveData u t)
                          (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                            (IsaWitness.Std.Leak.dataVATraceV3
                              (IsaWitness.Std.Leak.eventDelta u t))
                            (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))) :=
  @_root_.IsaWitness.Std.Leak.dataAbort_noDataV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheAbortQuiet
