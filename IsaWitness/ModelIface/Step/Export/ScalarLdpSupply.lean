/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_0
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.ModelIface.Arch.Interface.UserEntryVlow
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.PairRetrySupplyDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.ScalarLdpSupplyDefs
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarLdpSupply

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
set_option autoImplicit false
set_option maxHeartbeats 800000
export IsaWitness.Std.Translate.Proof (SavedUserSpsr AbortUserProjection AbortUserProjectionReady)

theorem memRead2_scalar_dichotomy :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            @Eq.{1} Bool ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.false →
              IsaWitness.Std.Mem.Store.MemPremises s →
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (Or
                      (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (Or
                        (@Eq.{1} Nat n
                          (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (Or
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    @Eq.{1} (Option.{0} Bool)
                        (@IsaWitness.Std.Translate.runVal Bool
                          (ArmFull.Functions.BigEndian acc.acctype) s)
                        (@Option.some.{0} Bool Bool.false) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                              (List.{0} IsaWitness.Std.Translate.Alt)
                              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc
                                    (@ArmFull.Functions.IsAligned__1
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va (@Nat.cast.{0} Int instNatCastInt n)))
                                  va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i n →
                                      @Eq.{1} Bool
                                        (IsaWitness.Std.Translate.isMMIO
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) pa i))
                                        Bool.false)
                                  (And
                                    (@LE.le.{0} Nat instLENat
                                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                        (@instHAdd.{0} Nat instAddNat) pa n)
                                      (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                        (@instHPow.{0, 0} Nat Nat
                                          (@instPowNat.{0} Nat instNatPowNat))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                          (instOfNatNat (nat_lit 56)))))
                                    (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (IsaWitness.Std.Translate.applyUpdate c.ee
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull s)
                                          alt.update)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.events
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s))))) →
                        IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc
                            (@ArmFull.Functions.IsAligned__1
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                              (@Nat.cast.{0} Int instNatCastInt n))
                            va →
                          Or
                            (@Exists.{1}
                              (BitVec
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              fun
                                (value :
                                  BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))) =>
                              @Exists.{1}
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull)
                                fun
                                  (final :
                                    @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull) =>
                                And
                                  (@Eq.{1}
                                    (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))))
                                    (ArmFull.Functions.Mem_read__2 va n acc Bool.false Bool.false
                                      s)
                                    (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))))
                                      value final))
                                  (IsaWitness.Std.Mem.Store.ReadPost s
                                    (IsaWitness.Std.Translate.translate c
                                      (IsaWitness.Std.Translate.memOf s)
                                      (IsaWitness.Std.Translate.accessOf acc
                                        (@ArmFull.Functions.IsAligned__1
                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                            (instOfNatNat (nat_lit 64)))
                                          va (@Nat.cast.{0} Int instNatCastInt n)))
                                      va)
                                    c.ee n value final))
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8))))))
                                  (ArmFull.Functions.Mem_read__2 va n acc Bool.false Bool.false s)
                                  (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    (@Sail.Error.User ArmFull.exception
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (And
                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                    (@ArmFull.Functions.IsAligned__1
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va (@Nat.cast.{0} Int instNatCastInt n))
                                    va final)
                                  (terminal final))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_scalar_dichotomy

theorem memRead2_pairQuantity_dichotomy :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            @Eq.{1} Bool ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.false →
              IsaWitness.Std.Mem.Store.MemPremises s →
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@Eq.{1} Nat n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    @Eq.{1} (Option.{0} Bool)
                        (@IsaWitness.Std.Translate.runVal Bool
                          (ArmFull.Functions.BigEndian acc.acctype) s)
                        (@Option.some.{0} Bool Bool.false) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                              (List.{0} IsaWitness.Std.Translate.Alt)
                              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc
                                    (IsaWitness.Std.Mem.Store.isAligned va
                                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                        (@instHDiv.{0} Nat Nat.instDiv) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2))))))
                                  va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i n →
                                      @Eq.{1} Bool
                                        (IsaWitness.Std.Translate.isMMIO
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) pa i))
                                        Bool.false)
                                  (And
                                    (@LE.le.{0} Nat instLENat
                                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                        (@instHAdd.{0} Nat instAddNat) pa n)
                                      (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                        (@instHPow.{0, 0} Nat Nat
                                          (@instPowNat.{0} Nat instNatPowNat))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                          (instOfNatNat (nat_lit 56)))))
                                    (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (IsaWitness.Std.Translate.applyUpdate c.ee
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull s)
                                          alt.update)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.events
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s))))) →
                        IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc
                            (IsaWitness.Std.Mem.Store.isAligned va
                              (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                            va →
                          Or
                            (@Exists.{1}
                              (BitVec
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              fun
                                (value :
                                  BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))) =>
                              @Exists.{1}
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull)
                                fun
                                  (final :
                                    @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull) =>
                                And
                                  (@Eq.{1}
                                    (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))))
                                    (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false s)
                                    (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))))
                                      value final))
                                  (IsaWitness.Std.Mem.Store.ReadPost s
                                    (IsaWitness.Std.Translate.translate c
                                      (IsaWitness.Std.Translate.memOf s)
                                      (IsaWitness.Std.Translate.accessOf acc
                                        (IsaWitness.Std.Mem.Store.isAligned va
                                          (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                            (@instHDiv.{0} Nat Nat.instDiv) n
                                            (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                              (instOfNatNat (nat_lit 2))))))
                                      va)
                                    c.ee n value final))
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8))))))
                                  (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false s)
                                  (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    (@Sail.Error.User ArmFull.exception
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (And
                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                    (IsaWitness.Std.Mem.Store.isAligned va
                                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                        (@instHDiv.{0} Nat Nat.instDiv) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))))
                                    va final)
                                  (terminal final))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_pairQuantity_dichotomy

theorem memSet2_scalar_dichotomy :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            IsaWitness.Std.Mem.Store.MemPremises s →
              ∀
                (value :
                  BitVec
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (Or
                      (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (Or
                        (@Eq.{1} Nat n
                          (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (Or
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    @Eq.{1} (Option.{0} Bool)
                        (@IsaWitness.Std.Translate.runVal Bool
                          (ArmFull.Functions.BigEndian acc.acctype) s)
                        (@Option.some.{0} Bool Bool.false) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                              (List.{0} IsaWitness.Std.Translate.Alt)
                              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc
                                    (@ArmFull.Functions.IsAligned__1
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va (@Nat.cast.{0} Int instNatCastInt n)))
                                  va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i n →
                                      @Eq.{1} Bool
                                        (IsaWitness.Std.Translate.isMMIO
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) pa i))
                                        Bool.false)
                                  (@LE.le.{0} Nat instLENat
                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                      (@instHAdd.{0} Nat instAddNat) pa n)
                                    (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                      (@instHPow.{0, 0} Nat Nat
                                        (@instPowNat.{0} Nat instNatPowNat))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                        (instOfNatNat (nat_lit 56)))))) →
                        IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc
                            (@ArmFull.Functions.IsAligned__1
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                              (@Nat.cast.{0} Int instNatCastInt n))
                            va →
                          Or
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit)
                                  (ArmFull.Functions.Mem_set__2 va n acc Bool.false Bool.false
                                    value s)
                                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit Unit.unit final))
                                (IsaWitness.Std.Mem.Store.StorePost s
                                  (IsaWitness.Std.Translate.translate c
                                    (IsaWitness.Std.Translate.memOf s)
                                    (IsaWitness.Std.Translate.accessOf acc
                                      (@ArmFull.Functions.IsAligned__1
                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                          (instOfNatNat (nat_lit 64)))
                                        va (@Nat.cast.{0} Int instNatCastInt n)))
                                    va)
                                  c.ee n
                                  (@Sail.BitVec.castWidth
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      n)
                                    value)
                                  final))
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit)
                                  (ArmFull.Functions.Mem_set__2 va n acc Bool.false Bool.false
                                    value s)
                                  (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit
                                    (@Sail.Error.User ArmFull.exception
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (And
                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                    (@ArmFull.Functions.IsAligned__1
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va (@Nat.cast.{0} Int instNatCastInt n))
                                    va final)
                                  (terminal final))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSet2_scalar_dichotomy

theorem memSet2_pairQuantity_dichotomy :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            IsaWitness.Std.Mem.Store.MemPremises s →
              ∀
                (value :
                  BitVec
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@Eq.{1} Nat n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    @Eq.{1} (Option.{0} Bool)
                        (@IsaWitness.Std.Translate.runVal Bool
                          (ArmFull.Functions.BigEndian acc.acctype) s)
                        (@Option.some.{0} Bool Bool.false) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                              (List.{0} IsaWitness.Std.Translate.Alt)
                              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc
                                    (IsaWitness.Std.Mem.Store.isAligned va
                                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                        (@instHDiv.{0} Nat Nat.instDiv) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2))))))
                                  va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i n →
                                      @Eq.{1} Bool
                                        (IsaWitness.Std.Translate.isMMIO
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) pa i))
                                        Bool.false)
                                  (@LE.le.{0} Nat instLENat
                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                      (@instHAdd.{0} Nat instAddNat) pa n)
                                    (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                      (@instHPow.{0, 0} Nat Nat
                                        (@instPowNat.{0} Nat instNatPowNat))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                        (instOfNatNat (nat_lit 56)))))) →
                        IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc
                            (IsaWitness.Std.Mem.Store.isAligned va
                              (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                            va →
                          Or
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit)
                                  (ArmFull.Functions.Mem_set__2 va n acc Bool.true Bool.false value
                                    s)
                                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit Unit.unit final))
                                (IsaWitness.Std.Mem.Store.PairPost s
                                  (IsaWitness.Std.Translate.translate c
                                    (IsaWitness.Std.Translate.memOf s)
                                    (IsaWitness.Std.Translate.accessOf acc
                                      (IsaWitness.Std.Mem.Store.isAligned va
                                        (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                          (@instHDiv.{0} Nat Nat.instDiv) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                            (instOfNatNat (nat_lit 2))))))
                                    va)
                                  c.ee n
                                  (@Sail.BitVec.castWidth
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      n)
                                    value)
                                  final))
                            (@Exists.{1}
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              fun
                                (final :
                                  @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull) =>
                              And
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit)
                                  (ArmFull.Functions.Mem_set__2 va n acc Bool.true Bool.false value
                                    s)
                                  (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit
                                    (@Sail.Error.User ArmFull.exception
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (And
                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                    (IsaWitness.Std.Mem.Store.isAligned va
                                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                                        (@instHDiv.{0} Nat Nat.instDiv) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))))
                                    va final)
                                  (terminal final))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSet2_pairQuantity_dichotomy

theorem savedUserSpsr_of_reads :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hFlags : IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] {s : IsaWitness.Std.State}
      {el : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))}
      {rec : ArmFull.ExceptionRecord} {off : Int} {q : IsaWitness.Std.Exception.EntryQ}
      {d : IsaWitness.Std.Exception.EntryDraws},
      @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                s).PSTATE.nRW
          (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
        q.Reads el rec off s →
          IsaWitness.Std.Translate.Proof.SavedUserSpsr
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
            (IsaWitness.Std.Exception.entrySpsr q rec d) :=
  @_root_.IsaWitness.Std.Translate.Proof.savedUserSpsr_of_reads

theorem dataAbort_entry_projection :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
      [hVlow : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts] {s : IsaWitness.Std.State}
      {c : IsaWitness.Std.Translate.Cfg} {acc : ArmFull.AccessDescriptor} {aligned : Bool}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))},
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.Cycle.Proof.ExecFrame
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
          @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                    s).PSTATE.nRW
              (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
            @Eq.{1} Bool
                (@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType acc.acctype
                  ArmFull.AccessType.AccessType_IFETCH)
                Bool.false →
              (∀ (before : IsaWitness.Std.State),
                  @Eq.{1} ArmFull.Regs
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        before)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        s) →
                    @Eq.{1} Unit
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        before)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        s)) →
                IsaWitness.Std.Translate.Proof.DataAbortEntryMem
                  (IsaWitness.Std.Translate.Proof.AbortUserProjectionReady s c acc aligned va) s c
                  acc aligned va :=
  @_root_.IsaWitness.Std.Translate.Proof.dataAbort_entry_projection

theorem abortUserProjection_through_userEnd :
    ∀ [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
      [hEnd : IsaWitness.ModelIface.Step.UserEndFrame.Facts] {s tE : IsaWitness.Std.State}
      {c : IsaWitness.Std.Translate.Cfg} {acc : ArmFull.AccessDescriptor} {aligned : Bool}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))},
      IsaWitness.Std.Translate.Proof.AbortUserProjectionReady s c acc aligned va tE →
        @Eq.{1} Bool
            (@Sail.ConcurrencyInterfaceV1.RegisterRef.get ArmFull.Regs Bool
              ArmFull.Register.ShouldAdvanceIT
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
            Bool.false →
          @Eq.{1} ArmFull.__InstrEnc
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                  s).__ThisInstrEnc
              ArmFull.__InstrEnc.__A64 →
            @Exists.{1} IsaWitness.Std.State fun (t : IsaWitness.Std.State) =>
              And
                (@Eq.{1}
                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                    Unit)
                  (IsaWitness.Std.UserView.userEnd tE)
                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                    Unit Unit.unit t))
                (IsaWitness.Std.Translate.Proof.AbortUserProjection s c acc aligned va t) :=
  @_root_.IsaWitness.Std.Translate.Proof.abortUserProjection_through_userEnd

end IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
