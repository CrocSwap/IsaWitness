/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1094
public import ArmFull.Fn.M1122
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.PairRetrySupplyDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairRetrySupply

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.PairRetrySupply
set_option autoImplicit false
set_option maxHeartbeats 800000
export IsaWitness.Std.Translate.Proof (DataAbortWitness DataAbortEntryMem)

theorem dataAbortEntryMem_mono :
    ∀ {t1 t2 : IsaWitness.Std.State → Prop} {s : IsaWitness.Std.State}
      {c : IsaWitness.Std.Translate.Cfg} {acc : ArmFull.AccessDescriptor} {aligned : Bool}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))},
      IsaWitness.Std.Translate.Proof.DataAbortEntryMem t1 s c acc aligned va →
        (∀ (u : IsaWitness.Std.State), t1 u → t2 u) →
          IsaWitness.Std.Translate.Proof.DataAbortEntryMem t2 s c acc aligned va :=
  @_root_.IsaWitness.Std.Translate.Proof.dataAbortEntryMem_mono

theorem translateData_fault_taken_with_mem :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Or (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR)
            (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_ASIMD) →
          ∀ (aligned : Bool),
            (∀ (alt : IsaWitness.Std.Translate.Alt),
                @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                    (List.{0} IsaWitness.Std.Translate.Alt)
                    (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                    (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                        (IsaWitness.Std.Translate.accessOf acc aligned) va).alts
                    alt →
                  @Exists.{1} IsaWitness.Std.Translate.FaultKind
                    fun (kind : IsaWitness.Std.Translate.FaultKind) =>
                    @Exists.{1} Nat fun (level : Nat) =>
                      @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                        (IsaWitness.Std.Translate.Outcome.fault kind level)) →
              IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc aligned va →
                ∀ (cut : IsaWitness.Std.State),
                  IsaWitness.Std.Translate.Proof.Frame s cut →
                    @Exists.{1} ArmFull.AddressDescriptor fun (ad : ArmFull.AddressDescriptor) =>
                      @Exists.{1}
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        fun
                          (u :
                            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull) =>
                        And
                          (@Eq.{1}
                            (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              ArmFull.AddressDescriptor)
                            (ArmFull.Functions.AArch64_TranslateAddress va acc aligned
                              (@Nat.cast.{0} Int instNatCastInt n) cut)
                            (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull)
                              ArmFull.AddressDescriptor ad u))
                          (And (@Eq.{1} Bool (ArmFull.Functions.IsFault ad) Bool.true)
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
                                  (ArmFull.Functions.AArch64_Abort va ad.fault u)
                                  (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    Unit
                                    (@Sail.Error.User ArmFull.exception
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (And
                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc aligned
                                    va final)
                                  (terminal final)))) :=
  @_root_.IsaWitness.Std.Translate.Proof.translateData_fault_taken_with_mem

theorem storeHalf_with_mem :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} {n : Nat},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            ∀
              (value :
                BitVec
                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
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
                    (∀ (alt : IsaWitness.Std.Translate.Alt),
                        @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                            (List.{0} IsaWitness.Std.Translate.Alt)
                            (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                            (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc Bool.true) va).alts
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
                                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                                    pa n)
                                  (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                    (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))
                                    (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                    (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                      (instOfNatNat (nat_lit 56)))))) →
                      IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc Bool.true
                          va →
                        @IsaWitness.Std.Translate.Proof.NormalOrTakenWith Unit
                          (fun (final : IsaWitness.Std.State) =>
                            And
                              (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc Bool.true va
                                final)
                              (terminal final))
                          (ArmFull.Functions.AArch64_MemSingle_set__1 va n acc Bool.true Bool.false
                            value)
                          s fun (x : Unit) (t : IsaWitness.Std.State) =>
                          IsaWitness.Std.Mem.Store.StorePost s
                            (IsaWitness.Std.Translate.translate c
                              (IsaWitness.Std.Translate.memOf s)
                              (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                            c.ee n
                            (@Sail.BitVec.castWidth
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)
                              value)
                            t :=
  @_root_.IsaWitness.Std.Translate.Proof.storeHalf_with_mem

theorem readHalf_with_mem :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} {n : Nat},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
            IsaWitness.Std.Mem.Store.MemPremises s →
              Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (Or
                      (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (Or
                        (@Eq.{1} Nat n
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                        (@Eq.{1} Nat n
                          (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
                IsaWitness.Std.Mem.Store.inQuantity16 va n →
                  (∀ (alt : IsaWitness.Std.Translate.Alt),
                      @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                          (List.{0} IsaWitness.Std.Translate.Alt)
                          (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                          (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                              (IsaWitness.Std.Translate.accessOf acc Bool.true) va).alts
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
                                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                                    pa n)
                                  (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                    (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))
                                    (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                    (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                      (instOfNatNat (nat_lit 56)))))
                                (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState
                                      ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc
                                      ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (IsaWitness.Std.Translate.applyUpdate c.ee
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull s)
                                      alt.update)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount
                                      ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput
                                      ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.events
                                      ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s))))) →
                    IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminal s c acc Bool.true
                        va →
                      @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                        (BitVec
                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                        (fun (final : IsaWitness.Std.State) =>
                          And
                            (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc Bool.true va
                              final)
                            (terminal final))
                        (ArmFull.Functions.AArch64_MemSingle_read va n acc Bool.true) s
                        fun
                          (v :
                            BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                          (t : IsaWitness.Std.State) =>
                        IsaWitness.Std.Mem.Store.ReadPost s
                          (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                            (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                          c.ee n v t :=
  @_root_.IsaWitness.Std.Translate.Proof.readHalf_with_mem

theorem set2_alignedPairCross_with_post :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
              ∀
                (v :
                  BitVec
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@Eq.{1} Nat n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
                  @Eq.{1} Bool
                      (IsaWitness.Std.Mem.Store.isAligned va
                        (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                      Bool.true →
                    Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                      @Eq.{1} (Option.{0} Bool)
                          (@IsaWitness.Std.Translate.runVal Bool
                            (ArmFull.Functions.BigEndian acc.acctype) s)
                          (@Option.some.{0} Bool Bool.false) →
                        ∀ (Stable FinalPost : IsaWitness.Std.State → Prop),
                          (∀
                              (low :
                                BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    (IsaWitness.Std.Mem.Store.readHalf n)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              (t : IsaWitness.Std.State),
                              IsaWitness.Std.Translate.Proof.Frame s t →
                                (∀ (j : Nat),
                                    @LT.lt.{0} Nat instLTNat j
                                        (IsaWitness.Std.Mem.Store.readHalf n) →
                                      @Eq.{1}
                                        (BitVec
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))
                                        (@BitVec.extractLsb'
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))
                                            j)
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))
                                          low)
                                        (@BitVec.extractLsb'
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat) n
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))
                                            j)
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))
                                          v)) →
                                  @IsaWitness.Std.Translate.Proof.NormalOrTakenWith Unit terminal
                                    (ArmFull.Functions.AArch64_MemSingle_set__1 va
                                      (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true
                                      Bool.false low)
                                    t fun (x : Unit) (u : IsaWitness.Std.State) =>
                                    And
                                      (@Eq.{1} ArmFull.Regs
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull u)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s))
                                      (Stable u)) →
                            (∀
                                (high :
                                  BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (IsaWitness.Std.Mem.Store.readHalf n)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
                                (t : IsaWitness.Std.State),
                                @Eq.{1} ArmFull.Regs
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull t)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s) →
                                  Stable t →
                                    (∀ (j : Nat),
                                        @LT.lt.{0} Nat instLTNat j
                                            (IsaWitness.Std.Mem.Store.readHalf n) →
                                          @Eq.{1}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8))))
                                            (@BitVec.extractLsb'
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (IsaWitness.Std.Mem.Store.readHalf n)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8)))
                                                j)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              high)
                                            (@BitVec.extractLsb'
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat) n
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8)))
                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                  (@instHAdd.{0} Nat instAddNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n) j))
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              v)) →
                                      @IsaWitness.Std.Translate.Proof.NormalOrTakenWith Unit
                                        terminal
                                        (ArmFull.Functions.AArch64_MemSingle_set__1
                                          (@Sail.BitVec.addInt
                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                              (instOfNatNat (nat_lit 64)))
                                            va
                                            (@Nat.cast.{0} Int instNatCastInt
                                              (IsaWitness.Std.Mem.Store.readHalf n)))
                                          (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true
                                          Bool.false high)
                                        t fun (x : Unit) (u : IsaWitness.Std.State) =>
                                        FinalPost u) →
                              @IsaWitness.Std.Translate.Proof.NormalOrTakenWith Unit terminal
                                (ArmFull.Functions.Mem_set__2 va n acc Bool.true Bool.false v) s
                                fun (x : Unit) (u : IsaWitness.Std.State) => FinalPost u :=
  @_root_.IsaWitness.Std.Translate.Proof.set2_alignedPairCross_with_post

theorem read2_alignedPairCross_with_post :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
              @Eq.{1} Bool
                  (IsaWitness.Std.Mem.Store.isAligned va
                    (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                  Bool.true →
                Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                  @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
                    @Eq.{1} (Option.{0} Bool)
                        (@IsaWitness.Std.Translate.runVal Bool
                          (ArmFull.Functions.BigEndian acc.acctype) s)
                        (@Option.some.{0} Bool Bool.false) →
                      ∀
                        (Stable :
                          BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                (IsaWitness.Std.Mem.Store.readHalf n)
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))) →
                            IsaWitness.Std.State → Prop)
                        (FinalPost :
                          BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                (IsaWitness.Std.Mem.Store.readHalf n)
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))) →
                            BitVec
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))) →
                              IsaWitness.Std.State → Prop),
                        (∀ (t : IsaWitness.Std.State),
                            IsaWitness.Std.Translate.Proof.Frame s t →
                              @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                                (BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    (IsaWitness.Std.Mem.Store.readHalf n)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                terminal
                                (ArmFull.Functions.AArch64_MemSingle_read va
                                  (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true)
                                t
                                fun
                                  (low :
                                    BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (IsaWitness.Std.Mem.Store.readHalf n)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                  (u : IsaWitness.Std.State) =>
                                And
                                  (@Eq.{1} ArmFull.Regs
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull u)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s))
                                  (Stable low u)) →
                          (∀
                              (low :
                                BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    (IsaWitness.Std.Mem.Store.readHalf n)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              (t : IsaWitness.Std.State),
                              @Eq.{1} ArmFull.Regs
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull t)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull s) →
                                Stable low t →
                                  @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (IsaWitness.Std.Mem.Store.readHalf n)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    terminal
                                    (ArmFull.Functions.AArch64_MemSingle_read
                                      (@Sail.BitVec.addInt
                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                          (instOfNatNat (nat_lit 64)))
                                        va
                                        (@Nat.cast.{0} Int instNatCastInt
                                          (IsaWitness.Std.Mem.Store.readHalf n)))
                                      (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true)
                                    t
                                    fun
                                      (high :
                                        BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))
                                      (u : IsaWitness.Std.State) =>
                                    And
                                      (@Eq.{1} ArmFull.Regs
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull u)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s))
                                      (FinalPost low high u)) →
                            @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                              (BitVec
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              terminal
                              (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false) s
                              fun
                                (value :
                                  BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
                                (final : IsaWitness.Std.State) =>
                              And
                                (@Eq.{1} ArmFull.Regs
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull final)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull s))
                                (@Exists.{1}
                                  (BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (IsaWitness.Std.Mem.Store.readHalf n)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
                                  fun
                                    (low :
                                      BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat)
                                          (IsaWitness.Std.Mem.Store.readHalf n)
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))) =>
                                  @Exists.{1}
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (IsaWitness.Std.Mem.Store.readHalf n)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    fun
                                      (high :
                                        BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))) =>
                                    @Exists.{1} IsaWitness.Std.State
                                      fun (exit : IsaWitness.Std.State) =>
                                      And
                                        (@Eq.{1}
                                          (BitVec
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat) n
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))))
                                          value
                                          (@Sail.BitVec.castWidth
                                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                              (@instHAdd.{0} Nat instAddNat)
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (IsaWitness.Std.Mem.Store.readHalf n)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (IsaWitness.Std.Mem.Store.readHalf n)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8)))))
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat) n
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8))))
                                            (@HAppend.hAppend.{0, 0, 0}
                                              (BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8)))))
                                              (BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8)))))
                                              (BitVec
                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                  (@instHAdd.{0} Nat instAddNat)
                                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                    (@instHMul.{0} Nat instMulNat)
                                                    (IsaWitness.Std.Mem.Store.readHalf n)
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                      (instOfNatNat (nat_lit 8))))
                                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                    (@instHMul.{0} Nat instMulNat)
                                                    (IsaWitness.Std.Mem.Store.readHalf n)
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                      (instOfNatNat (nat_lit 8))))))
                                              (@BitVec.instHAppendHAddNat
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8))))
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8)))))
                                              high low)))
                                        (And (IsaWitness.Std.Translate.Proof.Frame exit final)
                                          (FinalPost low high exit))) :=
  @_root_.IsaWitness.Std.Translate.Proof.read2_alignedPairCross_with_post

theorem memSet2_pairAlignedCross_retry :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminalLow : IsaWitness.Std.State → Prop}
      {terminalHigh :
        {n : Nat} →
          BitVec
              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                (IsaWitness.Std.Mem.Store.readHalf n)) →
            IsaWitness.Std.State → IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
              ∀
                (value :
                  BitVec
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@Eq.{1} Nat n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
                  @Eq.{1} Bool
                      (IsaWitness.Std.Mem.Store.isAligned va
                        (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                      Bool.true →
                    Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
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
                                    (IsaWitness.Std.Translate.accessOf acc Bool.true) va).alts
                                alt →
                              ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                                @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                    (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                  And
                                    (∀ (i : Nat),
                                      @LT.lt.{0} Nat instLTNat i
                                          (IsaWitness.Std.Mem.Store.readHalf n) →
                                        @Eq.{1} Bool
                                          (IsaWitness.Std.Translate.isMMIO
                                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                              (@instHAdd.{0} Nat instAddNat) pa i))
                                          Bool.false)
                                    (@LE.le.{0} Nat instLENat
                                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                        (@instHAdd.{0} Nat instAddNat) pa
                                        (IsaWitness.Std.Mem.Store.readHalf n))
                                      (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                        (@instHPow.{0, 0} Nat Nat
                                          (@instPowNat.{0} Nat instNatPowNat))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                          (instOfNatNat (nat_lit 56)))))) →
                          (∀
                              (low :
                                BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    (IsaWitness.Std.Mem.Store.readHalf n)))
                              (t : IsaWitness.Std.State),
                              IsaWitness.Std.Mem.Store.StorePost s
                                  (IsaWitness.Std.Translate.translate c
                                    (IsaWitness.Std.Translate.memOf s)
                                    (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                                  c.ee (IsaWitness.Std.Mem.Store.readHalf n) low t →
                                And
                                  (IsaWitness.Std.Translate.InScope t
                                    (@Sail.BitVec.addInt
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va
                                      (@Nat.cast.{0} Int instNatCastInt
                                        (IsaWitness.Std.Mem.Store.readHalf n)))
                                    acc c)
                                  (∀ (alt : IsaWitness.Std.Translate.Alt),
                                    @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                                        (List.{0} IsaWitness.Std.Translate.Alt)
                                        (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                                        (IsaWitness.Std.Translate.translate c
                                            (IsaWitness.Std.Translate.memOf t)
                                            (IsaWitness.Std.Translate.accessOf acc Bool.true)
                                            (@Sail.BitVec.addInt
                                              (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                (instOfNatNat (nat_lit 64)))
                                              va
                                              (@Nat.cast.{0} Int instNatCastInt
                                                (IsaWitness.Std.Mem.Store.readHalf n)))).alts
                                        alt →
                                      ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs)
                                        (ng gp : Bool),
                                        @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                            (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                          And
                                            (∀ (i : Nat),
                                              @LT.lt.{0} Nat instLTNat i
                                                  (IsaWitness.Std.Mem.Store.readHalf n) →
                                                @Eq.{1} Bool
                                                  (IsaWitness.Std.Translate.isMMIO
                                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                      (@instHAdd.{0} Nat instAddNat) pa i))
                                                  Bool.false)
                                            (@LE.le.{0} Nat instLENat
                                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                (@instHAdd.{0} Nat instAddNat) pa
                                                (IsaWitness.Std.Mem.Store.readHalf n))
                                              (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                                (@instHPow.{0, 0} Nat Nat
                                                  (@instPowNat.{0} Nat instNatPowNat))
                                                (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                                  (instOfNatNat (nat_lit 2)))
                                                (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                  (instOfNatNat (nat_lit 56))))))) →
                            IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminalLow s c acc
                                Bool.true va →
                              (∀
                                  (low :
                                    BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))
                                        (IsaWitness.Std.Mem.Store.readHalf n)))
                                  (t : IsaWitness.Std.State),
                                  (∀ (j : Nat),
                                      @LT.lt.{0} Nat instLTNat j
                                          (IsaWitness.Std.Mem.Store.readHalf n) →
                                        @Eq.{1}
                                          (BitVec
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))
                                          (@BitVec.extractLsb'
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              (IsaWitness.Std.Mem.Store.readHalf n))
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              j)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))
                                            low)
                                          (@BitVec.extractLsb'
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat) n
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8))))
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              j)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))
                                            value)) →
                                    IsaWitness.Std.Mem.Store.StorePost s
                                        (IsaWitness.Std.Translate.translate c
                                          (IsaWitness.Std.Translate.memOf s)
                                          (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                                        c.ee (IsaWitness.Std.Mem.Store.readHalf n) low t →
                                      IsaWitness.Std.Translate.Proof.DataAbortEntryMem
                                        (@terminalHigh n low t) t c acc Bool.true
                                        (@Sail.BitVec.addInt
                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                            (instOfNatNat (nat_lit 64)))
                                          va
                                          (@Nat.cast.{0} Int instNatCastInt
                                            (IsaWitness.Std.Mem.Store.readHalf n)))) →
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
                                    @Exists.{1} IsaWitness.Std.State
                                      fun (mid : IsaWitness.Std.State) =>
                                      @Exists.{1}
                                        (BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))
                                            (IsaWitness.Std.Mem.Store.readHalf n)))
                                        fun
                                          (low :
                                            BitVec
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8)))
                                                (IsaWitness.Std.Mem.Store.readHalf n))) =>
                                        @Exists.{1}
                                          (BitVec
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              (IsaWitness.Std.Mem.Store.readHalf n)))
                                          fun
                                            (high :
                                              BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8)))
                                                  (IsaWitness.Std.Mem.Store.readHalf n))) =>
                                          And
                                            (@Eq.{1}
                                              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                Unit)
                                              (ArmFull.Functions.Mem_set__2 va n acc Bool.true
                                                Bool.false value s)
                                              (@EStateM.Result.ok.{0}
                                                (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                Unit Unit.unit final))
                                            (And
                                              (∀ (j : Nat),
                                                @LT.lt.{0} Nat instLTNat j
                                                    (IsaWitness.Std.Mem.Store.readHalf n) →
                                                  @Eq.{1}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        (IsaWitness.Std.Mem.Store.readHalf n))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        j)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      low)
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat) n
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8))))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        j)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      value))
                                              (And
                                                (∀ (j : Nat),
                                                  @LT.lt.{0} Nat instLTNat j
                                                      (IsaWitness.Std.Mem.Store.readHalf n) →
                                                    @Eq.{1}
                                                      (BitVec
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8))))
                                                      (@BitVec.extractLsb'
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))
                                                          (IsaWitness.Std.Mem.Store.readHalf n))
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))
                                                          j)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        high)
                                                      (@BitVec.extractLsb'
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat) n
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8))))
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat)
                                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                                            j))
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        value))
                                                (And
                                                  (IsaWitness.Std.Mem.Store.StorePost s
                                                    (IsaWitness.Std.Translate.translate c
                                                      (IsaWitness.Std.Translate.memOf s)
                                                      (IsaWitness.Std.Translate.accessOf acc
                                                        Bool.true)
                                                      va)
                                                    c.ee (IsaWitness.Std.Mem.Store.readHalf n) low
                                                    mid)
                                                  (IsaWitness.Std.Mem.Store.StorePost mid
                                                    (IsaWitness.Std.Translate.translate c
                                                      (IsaWitness.Std.Translate.memOf mid)
                                                      (IsaWitness.Std.Translate.accessOf acc
                                                        Bool.true)
                                                      (@Sail.BitVec.addInt
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                          (instOfNatNat (nat_lit 64)))
                                                        va
                                                        (@Nat.cast.{0} Int instNatCastInt
                                                          (IsaWitness.Std.Mem.Store.readHalf n))))
                                                    c.ee (IsaWitness.Std.Mem.Store.readHalf n) high
                                                    final)))))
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
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull)
                                          Unit)
                                        (ArmFull.Functions.Mem_set__2 va n acc Bool.true Bool.false
                                          value s)
                                        (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull)
                                          Unit
                                          (@Sail.Error.User ArmFull.exception
                                            (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                          final))
                                      (Or
                                        (And
                                          (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                            Bool.true va final)
                                          (terminalLow final))
                                        (@Exists.{1}
                                          (BitVec
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              (IsaWitness.Std.Mem.Store.readHalf n)))
                                          fun
                                            (low :
                                              BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8)))
                                                  (IsaWitness.Std.Mem.Store.readHalf n))) =>
                                          @Exists.{1} IsaWitness.Std.State
                                            fun (mid : IsaWitness.Std.State) =>
                                            And
                                              (∀ (j : Nat),
                                                @LT.lt.{0} Nat instLTNat j
                                                    (IsaWitness.Std.Mem.Store.readHalf n) →
                                                  @Eq.{1}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        (IsaWitness.Std.Mem.Store.readHalf n))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        j)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      low)
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat) n
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8))))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        j)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      value))
                                              (And
                                                (IsaWitness.Std.Mem.Store.StorePost s
                                                  (IsaWitness.Std.Translate.translate c
                                                    (IsaWitness.Std.Translate.memOf s)
                                                    (IsaWitness.Std.Translate.accessOf acc
                                                      Bool.true)
                                                    va)
                                                  c.ee (IsaWitness.Std.Mem.Store.readHalf n) low
                                                  mid)
                                                (And
                                                  (IsaWitness.Std.Translate.Proof.DataAbortWitness
                                                    mid c acc Bool.true
                                                    (@Sail.BitVec.addInt
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                        (instOfNatNat (nat_lit 64)))
                                                      va
                                                      (@Nat.cast.{0} Int instNatCastInt
                                                        (IsaWitness.Std.Mem.Store.readHalf n)))
                                                    final)
                                                  (@terminalHigh n low mid final)))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSet2_pairAlignedCross_retry

theorem memRead2_pairAlignedCross_retry :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminalLow : IsaWitness.Std.State → Prop}
      {terminalHigh :
        {n : Nat} →
          BitVec
              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                (IsaWitness.Std.Mem.Store.readHalf n)
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))) →
            IsaWitness.Std.State → IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) →
              @Eq.{1} Bool
                  (IsaWitness.Std.Mem.Store.isAligned va
                    (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                  Bool.true →
                Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                  @Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR →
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
                                  (IsaWitness.Std.Translate.accessOf acc Bool.true) va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i
                                        (IsaWitness.Std.Mem.Store.readHalf n) →
                                      @Eq.{1} Bool
                                        (IsaWitness.Std.Translate.isMMIO
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) pa i))
                                        Bool.false)
                                  (And
                                    (@LE.le.{0} Nat instLENat
                                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                        (@instHAdd.{0} Nat instAddNat) pa
                                        (IsaWitness.Std.Mem.Store.readHalf n))
                                      (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                        (@instHPow.{0, 0} Nat Nat
                                          (@instPowNat.{0} Nat instNatPowNat))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))
                                        (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                          (instOfNatNat (nat_lit 56)))))
                                    (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked
                                      (IsaWitness.Std.Mem.Store.readHalf n) pa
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
                        (∀
                            (low :
                              BitVec
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            (t : IsaWitness.Std.State),
                            IsaWitness.Std.Mem.Store.ReadPost s
                                (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                                c.ee (IsaWitness.Std.Mem.Store.readHalf n) low t →
                              And
                                (IsaWitness.Std.Translate.InScope t
                                  (@Sail.BitVec.addInt
                                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    va
                                    (@Nat.cast.{0} Int instNatCastInt
                                      (IsaWitness.Std.Mem.Store.readHalf n)))
                                  acc c)
                                (∀ (alt : IsaWitness.Std.Translate.Alt),
                                  @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                                      (List.{0} IsaWitness.Std.Translate.Alt)
                                      (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                                      (IsaWitness.Std.Translate.translate c
                                          (IsaWitness.Std.Translate.memOf t)
                                          (IsaWitness.Std.Translate.accessOf acc Bool.true)
                                          (@Sail.BitVec.addInt
                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                              (instOfNatNat (nat_lit 64)))
                                            va
                                            (@Nat.cast.{0} Int instNatCastInt
                                              (IsaWitness.Std.Mem.Store.readHalf n)))).alts
                                      alt →
                                    ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs)
                                      (ng gp : Bool),
                                      @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                          (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                        And
                                          (∀ (i : Nat),
                                            @LT.lt.{0} Nat instLTNat i
                                                (IsaWitness.Std.Mem.Store.readHalf n) →
                                              @Eq.{1} Bool
                                                (IsaWitness.Std.Translate.isMMIO
                                                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                    (@instHAdd.{0} Nat instAddNat) pa i))
                                                Bool.false)
                                          (And
                                            (@LE.le.{0} Nat instLENat
                                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                (@instHAdd.{0} Nat instAddNat) pa
                                                (IsaWitness.Std.Mem.Store.readHalf n))
                                              (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                                (@instHPow.{0, 0} Nat Nat
                                                  (@instPowNat.{0} Nat instNatPowNat))
                                                (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                                  (instOfNatNat (nat_lit 2)))
                                                (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                                  (instOfNatNat (nat_lit 56)))))
                                            (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked
                                              (IsaWitness.Std.Mem.Store.readHalf n) pa
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.mk
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (IsaWitness.Std.Translate.applyUpdate c.ee
                                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                    ArmFull.Regs
                                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                    ArmFull.instArch_armFull t)
                                                  alt.update)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.events
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)))))) →
                          IsaWitness.Std.Translate.Proof.DataAbortEntryMem terminalLow s c acc
                              Bool.true va →
                            (∀
                                (low :
                                  BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (IsaWitness.Std.Mem.Store.readHalf n)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
                                (t : IsaWitness.Std.State),
                                IsaWitness.Std.Mem.Store.ReadPost s
                                    (IsaWitness.Std.Translate.translate c
                                      (IsaWitness.Std.Translate.memOf s)
                                      (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                                    c.ee (IsaWitness.Std.Mem.Store.readHalf n) low t →
                                  IsaWitness.Std.Translate.Proof.DataAbortEntryMem
                                    (@terminalHigh n low t) t c acc Bool.true
                                    (@Sail.BitVec.addInt
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va
                                      (@Nat.cast.{0} Int instNatCastInt
                                        (IsaWitness.Std.Mem.Store.readHalf n)))) →
                              Or
                                (@Exists.{1}
                                  (BitVec
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat) n
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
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
                                    @Exists.{1} IsaWitness.Std.State
                                      fun (mid : IsaWitness.Std.State) =>
                                      @Exists.{1}
                                        (BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))
                                        fun
                                          (low :
                                            BitVec
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (IsaWitness.Std.Mem.Store.readHalf n)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))) =>
                                        @Exists.{1}
                                          (BitVec
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (IsaWitness.Std.Mem.Store.readHalf n)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))))
                                          fun
                                            (high :
                                              BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (IsaWitness.Std.Mem.Store.readHalf n)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                    (instOfNatNat (nat_lit 8))))) =>
                                          And
                                            (@Eq.{1}
                                              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                (BitVec
                                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                    (@instHMul.{0} Nat instMulNat) n
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                      (instOfNatNat (nat_lit 8))))))
                                              (ArmFull.Functions.Mem_read__2 va n acc Bool.true
                                                Bool.false s)
                                              (@EStateM.Result.ok.{0}
                                                (Sail.Error ArmFull.exception)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull)
                                                (BitVec
                                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                    (@instHMul.{0} Nat instMulNat) n
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                      (instOfNatNat (nat_lit 8)))))
                                                value final))
                                            (And
                                              (@Eq.{1} ArmFull.Regs
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull final)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull s))
                                              (And
                                                (@Eq.{1}
                                                  (BitVec
                                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                      (@instHMul.{0} Nat instMulNat) n
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))))
                                                  value
                                                  (@Sail.BitVec.castWidth
                                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                      (@instHAdd.{0} Nat instAddNat)
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (IsaWitness.Std.Mem.Store.readHalf n)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8))))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (IsaWitness.Std.Mem.Store.readHalf n)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))))
                                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                      (@instHMul.{0} Nat instMulNat) n
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@HAppend.hAppend.{0, 0, 0}
                                                      (BitVec
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (IsaWitness.Std.Mem.Store.readHalf n)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))))
                                                      (BitVec
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (IsaWitness.Std.Mem.Store.readHalf n)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))))
                                                      (BitVec
                                                        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                          (@instHAdd.{0} Nat instAddNat)
                                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                            (@instHMul.{0} Nat instMulNat)
                                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8))))
                                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                            (@instHMul.{0} Nat instMulNat)
                                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8))))))
                                                      (@BitVec.instHAppendHAddNat
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (IsaWitness.Std.Mem.Store.readHalf n)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8))))
                                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                          (@instHMul.{0} Nat instMulNat)
                                                          (IsaWitness.Std.Mem.Store.readHalf n)
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                            (instOfNatNat (nat_lit 8)))))
                                                      high low)))
                                                (And
                                                  (IsaWitness.Std.Mem.Store.ReadPost s
                                                    (IsaWitness.Std.Translate.translate c
                                                      (IsaWitness.Std.Translate.memOf s)
                                                      (IsaWitness.Std.Translate.accessOf acc
                                                        Bool.true)
                                                      va)
                                                    c.ee (IsaWitness.Std.Mem.Store.readHalf n) low
                                                    mid)
                                                  (IsaWitness.Std.Mem.Store.ReadPost mid
                                                    (IsaWitness.Std.Translate.translate c
                                                      (IsaWitness.Std.Translate.memOf mid)
                                                      (IsaWitness.Std.Translate.accessOf acc
                                                        Bool.true)
                                                      (@Sail.BitVec.addInt
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                          (instOfNatNat (nat_lit 64)))
                                                        va
                                                        (@Nat.cast.{0} Int instNatCastInt
                                                          (IsaWitness.Std.Mem.Store.readHalf n))))
                                                    c.ee (IsaWitness.Std.Mem.Store.readHalf n) high
                                                    final)))))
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
                                      (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false
                                        s)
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
                                    (Or
                                      (And
                                        (IsaWitness.Std.Translate.Proof.DataAbortWitness s c acc
                                          Bool.true va final)
                                        (terminalLow final))
                                      (@Exists.{1}
                                        (BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat)
                                            (IsaWitness.Std.Mem.Store.readHalf n)
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))
                                        fun
                                          (low :
                                            BitVec
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (IsaWitness.Std.Mem.Store.readHalf n)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))) =>
                                        @Exists.{1} IsaWitness.Std.State
                                          fun (mid : IsaWitness.Std.State) =>
                                          And
                                            (IsaWitness.Std.Mem.Store.ReadPost s
                                              (IsaWitness.Std.Translate.translate c
                                                (IsaWitness.Std.Translate.memOf s)
                                                (IsaWitness.Std.Translate.accessOf acc Bool.true)
                                                va)
                                              c.ee (IsaWitness.Std.Mem.Store.readHalf n) low mid)
                                            (And
                                              (IsaWitness.Std.Translate.Proof.DataAbortWitness mid
                                                c acc Bool.true
                                                (@Sail.BitVec.addInt
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64)))
                                                  va
                                                  (@Nat.cast.{0} Int instNatCastInt
                                                    (IsaWitness.Std.Mem.Store.readHalf n)))
                                                final)
                                              (@terminalHigh n low mid final))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_pairAlignedCross_retry

theorem storePost_physFrame :
    ∀ {s s' : IsaWitness.Std.State} {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)},
      IsaWitness.Std.Mem.Store.StorePost s r ee n v s' →
        @Exists.{1} IsaWitness.Std.Translate.Alt fun (alt : IsaWitness.Std.Translate.Alt) =>
          And
            (@Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
              (List.{0} IsaWitness.Std.Translate.Alt)
              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt) r.alts alt)
            (@Exists.{1} Nat fun (pa : Nat) =>
              @Exists.{1} IsaWitness.Std.Translate.Attrs
                fun (a : IsaWitness.Std.Translate.Attrs) =>
                @Exists.{1} Bool fun (g : Bool) =>
                  @Exists.{1} Bool fun (p : Bool) =>
                    And
                      (@Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                        (IsaWitness.Std.Translate.Outcome.ok pa a g p))
                      (And
                        (@Eq.{1} ArmFull.Regs
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s')
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s))
                        (And
                          (∀ (j : Nat),
                            @LT.lt.{0} Nat instLTNat j n →
                              @Eq.{1}
                                (Option.{0}
                                  (BitVec
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                (@Std.ExtHashMap.get?.{0, 0} Nat
                                  (BitVec
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                  instHashableNat
                                  (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                    Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                                  (@instLawfulHashableOfLawfulBEq.{0} Nat
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                    instHashableNat Nat.instLawfulBEq)
                                  (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                    ArmFull.instArch_armFull s')
                                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                                    pa j))
                                (@Option.some.{0}
                                  (BitVec
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                  (@BitVec.extractLsb'
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      n)
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      j)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                    v)))
                          (∀ (q : Nat),
                            Not
                                (And (@LE.le.{0} Nat instLENat pa q)
                                  (@LT.lt.{0} Nat instLTNat q
                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                      (@instHAdd.{0} Nat instAddNat) pa n))) →
                              (∀ (lu : IsaWitness.Std.Translate.LeafUpdate),
                                  @Eq.{1} (Option.{0} IsaWitness.Std.Translate.LeafUpdate)
                                      alt.update
                                      (@Option.some.{0} IsaWitness.Std.Translate.LeafUpdate lu) →
                                    Not
                                      (And (@LE.le.{0} Nat instLENat lu.addr q)
                                        (@LT.lt.{0} Nat instLTNat q
                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                            (@instHAdd.{0} Nat instAddNat) lu.addr
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))))) →
                                @Eq.{1}
                                  (Option.{0}
                                    (BitVec
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))))
                                  (@Std.ExtHashMap.get?.{0, 0} Nat
                                    (BitVec
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                    instHashableNat
                                    (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                      (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                      Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                                    (@instLawfulHashableOfLawfulBEq.{0} Nat
                                      (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                      instHashableNat Nat.instLawfulBEq)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s')
                                    q)
                                  (@Std.ExtHashMap.get?.{0, 0} Nat
                                    (BitVec
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                    instHashableNat
                                    (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                      (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                      Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                                    (@instLawfulHashableOfLawfulBEq.{0} Nat
                                      (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                      instHashableNat Nat.instLawfulBEq)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s)
                                    q))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.storePost_physFrame

theorem readPost_physFrame :
    ∀ {s s' : IsaWitness.Std.State} {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))},
      IsaWitness.Std.Mem.Store.ReadPost s r ee n v s' →
        @Exists.{1} IsaWitness.Std.Translate.Alt fun (alt : IsaWitness.Std.Translate.Alt) =>
          And
            (@Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
              (List.{0} IsaWitness.Std.Translate.Alt)
              (@List.instMembership.{0} IsaWitness.Std.Translate.Alt) r.alts alt)
            (@Exists.{1} Nat fun (pa : Nat) =>
              @Exists.{1} IsaWitness.Std.Translate.Attrs
                fun (a : IsaWitness.Std.Translate.Attrs) =>
                @Exists.{1} Bool fun (g : Bool) =>
                  @Exists.{1} Bool fun (p : Bool) =>
                    And
                      (@Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                        (IsaWitness.Std.Translate.Outcome.ok pa a g p))
                      (And
                        (@Eq.{1} ArmFull.Regs
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s')
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s))
                        (∀ (q : Nat),
                          (∀ (lu : IsaWitness.Std.Translate.LeafUpdate),
                              @Eq.{1} (Option.{0} IsaWitness.Std.Translate.LeafUpdate) alt.update
                                  (@Option.some.{0} IsaWitness.Std.Translate.LeafUpdate lu) →
                                Not
                                  (And (@LE.le.{0} Nat instLENat lu.addr q)
                                    (@LT.lt.{0} Nat instLTNat q
                                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                        (@instHAdd.{0} Nat instAddNat) lu.addr
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8))))))) →
                            @Eq.{1}
                              (Option.{0}
                                (BitVec
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                              (@Std.ExtHashMap.get?.{0, 0} Nat
                                (BitVec
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                                (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                  Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                                (@instLawfulHashableOfLawfulBEq.{0} Nat
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                  instHashableNat Nat.instLawfulBEq)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull s')
                                q)
                              (@Std.ExtHashMap.get?.{0, 0} Nat
                                (BitVec
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                                (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                  Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                                (@instLawfulHashableOfLawfulBEq.{0} Nat
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                  instHashableNat Nat.instLawfulBEq)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull s)
                                q)))) :=
  @_root_.IsaWitness.Std.Translate.Proof.readPost_physFrame

theorem storePost_split_phys :
    ∀ {s mid fin : IsaWitness.Std.State} {r1 r2 : IsaWitness.Std.Translate.Result} {ee : Bool}
      {h : Nat}
      {low high :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)},
      IsaWitness.Std.Mem.Store.StorePost s r1 ee h low mid →
        IsaWitness.Std.Mem.Store.StorePost mid r2 ee h high fin →
          @Exists.{1} IsaWitness.Std.Translate.Alt fun (alt1 : IsaWitness.Std.Translate.Alt) =>
            And
              (@Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                (List.{0} IsaWitness.Std.Translate.Alt)
                (@List.instMembership.{0} IsaWitness.Std.Translate.Alt) r1.alts alt1)
              (@Exists.{1} IsaWitness.Std.Translate.Alt
                fun (alt2 : IsaWitness.Std.Translate.Alt) =>
                And
                  (@Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                    (List.{0} IsaWitness.Std.Translate.Alt)
                    (@List.instMembership.{0} IsaWitness.Std.Translate.Alt) r2.alts alt2)
                  (@Exists.{1} Nat fun (pa1 : Nat) =>
                    @Exists.{1} IsaWitness.Std.Translate.Attrs
                      fun (a1 : IsaWitness.Std.Translate.Attrs) =>
                      @Exists.{1} Bool fun (g1 : Bool) =>
                        @Exists.{1} Bool fun (gp1 : Bool) =>
                          @Exists.{1} Nat fun (pa2 : Nat) =>
                            @Exists.{1} IsaWitness.Std.Translate.Attrs
                              fun (a2 : IsaWitness.Std.Translate.Attrs) =>
                              @Exists.{1} Bool fun (g2 : Bool) =>
                                @Exists.{1} Bool fun (gp2 : Bool) =>
                                  And
                                    (@Eq.{1} IsaWitness.Std.Translate.Outcome alt1.outcome
                                      (IsaWitness.Std.Translate.Outcome.ok pa1 a1 g1 gp1))
                                    (And
                                      (@Eq.{1} IsaWitness.Std.Translate.Outcome alt2.outcome
                                        (IsaWitness.Std.Translate.Outcome.ok pa2 a2 g2 gp2))
                                      (And
                                        (@Eq.{1} ArmFull.Regs
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull mid)
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull s))
                                        (And
                                          (@Eq.{1} ArmFull.Regs
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull fin)
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull s))
                                          (And
                                            (∀ (j : Nat),
                                              @LT.lt.{0} Nat instLTNat j h →
                                                @Eq.{1}
                                                  (Option.{0}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))))
                                                  (@Std.ExtHashMap.get?.{0, 0} Nat
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@instBEqOfDecidableEq.{0} Nat
                                                      instDecidableEqNat)
                                                    instHashableNat
                                                    (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0}
                                                      Nat
                                                      (@instBEqOfDecidableEq.{0} Nat
                                                        instDecidableEqNat)
                                                      instLENat Nat.instLawfulOrderBEq
                                                      Lean.Grind.instIsPreorderNat)
                                                    (@instLawfulHashableOfLawfulBEq.{0} Nat
                                                      (@instBEqOfDecidableEq.{0} Nat
                                                        instDecidableEqNat)
                                                      instHashableNat Nat.instLawfulBEq)
                                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                      ArmFull.Regs
                                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                      ArmFull.instArch_armFull fin)
                                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                      (@instHAdd.{0} Nat instAddNat) pa2 j))
                                                  (@Option.some.{0}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        h)
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        j)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      high)))
                                            (And
                                              (∀ (j : Nat),
                                                @LT.lt.{0} Nat instLTNat j h →
                                                  Not
                                                      (And
                                                        (@LE.le.{0} Nat instLENat pa2
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat) pa1 j))
                                                        (@LT.lt.{0} Nat instLTNat
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat) pa1 j)
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat) pa2
                                                            h))) →
                                                    (∀ (lu2 : IsaWitness.Std.Translate.LeafUpdate),
                                                        @Eq.{1}
                                                            (Option.{0}
                                                              IsaWitness.Std.Translate.LeafUpdate)
                                                            alt2.update
                                                            (@Option.some.{0}
                                                              IsaWitness.Std.Translate.LeafUpdate
                                                              lu2) →
                                                          Not
                                                            (And
                                                              (@LE.le.{0} Nat instLENat lu2.addr
                                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                                  (@instHAdd.{0} Nat instAddNat)
                                                                  pa1 j))
                                                              (@LT.lt.{0} Nat instLTNat
                                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                                  (@instHAdd.{0} Nat instAddNat)
                                                                  pa1 j)
                                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                                  (@instHAdd.{0} Nat instAddNat)
                                                                  lu2.addr
                                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                    (instOfNatNat
                                                                      (nat_lit 8))))))) →
                                                      @Eq.{1}
                                                        (Option.{0}
                                                          (BitVec
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8)))))
                                                        (@Std.ExtHashMap.get?.{0, 0} Nat
                                                          (BitVec
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8))))
                                                          (@instBEqOfDecidableEq.{0} Nat
                                                            instDecidableEqNat)
                                                          instHashableNat
                                                          (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0}
                                                            Nat
                                                            (@instBEqOfDecidableEq.{0} Nat
                                                              instDecidableEqNat)
                                                            instLENat Nat.instLawfulOrderBEq
                                                            Lean.Grind.instIsPreorderNat)
                                                          (@instLawfulHashableOfLawfulBEq.{0} Nat
                                                            (@instBEqOfDecidableEq.{0} Nat
                                                              instDecidableEqNat)
                                                            instHashableNat Nat.instLawfulBEq)
                                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                            ArmFull.Regs
                                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                            ArmFull.instArch_armFull fin)
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat) pa1 j))
                                                        (@Option.some.{0}
                                                          (BitVec
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8))))
                                                          (@BitVec.extractLsb'
                                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                              (@instHMul.{0} Nat instMulNat)
                                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                (instOfNatNat (nat_lit 8)))
                                                              h)
                                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                              (@instHMul.{0} Nat instMulNat)
                                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                (instOfNatNat (nat_lit 8)))
                                                              j)
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                              (instOfNatNat (nat_lit 8)))
                                                            low)))
                                              (∀ (q : Nat),
                                                Not
                                                    (And (@LE.le.{0} Nat instLENat pa1 q)
                                                      (@LT.lt.{0} Nat instLTNat q
                                                        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                          (@instHAdd.{0} Nat instAddNat) pa1 h))) →
                                                  Not
                                                      (And (@LE.le.{0} Nat instLENat pa2 q)
                                                        (@LT.lt.{0} Nat instLTNat q
                                                          (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                            (@instHAdd.{0} Nat instAddNat) pa2
                                                            h))) →
                                                    (∀ (lu1 : IsaWitness.Std.Translate.LeafUpdate),
                                                        @Eq.{1}
                                                            (Option.{0}
                                                              IsaWitness.Std.Translate.LeafUpdate)
                                                            alt1.update
                                                            (@Option.some.{0}
                                                              IsaWitness.Std.Translate.LeafUpdate
                                                              lu1) →
                                                          Not
                                                            (And
                                                              (@LE.le.{0} Nat instLENat lu1.addr q)
                                                              (@LT.lt.{0} Nat instLTNat q
                                                                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                                  (@instHAdd.{0} Nat instAddNat)
                                                                  lu1.addr
                                                                  (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                    (instOfNatNat
                                                                      (nat_lit 8))))))) →
                                                      (∀
                                                          (lu2 :
                                                            IsaWitness.Std.Translate.LeafUpdate),
                                                          @Eq.{1}
                                                              (Option.{0}
                                                                IsaWitness.Std.Translate.LeafUpdate)
                                                              alt2.update
                                                              (@Option.some.{0}
                                                                IsaWitness.Std.Translate.LeafUpdate
                                                                lu2) →
                                                            Not
                                                              (And
                                                                (@LE.le.{0} Nat instLENat lu2.addr
                                                                  q)
                                                                (@LT.lt.{0} Nat instLTNat q
                                                                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                                    (@instHAdd.{0} Nat instAddNat)
                                                                    lu2.addr
                                                                    (@OfNat.ofNat.{0} Nat
                                                                      (nat_lit 8)
                                                                      (instOfNatNat
                                                                        (nat_lit 8))))))) →
                                                        @Eq.{1}
                                                          (Option.{0}
                                                            (BitVec
                                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                (instOfNatNat (nat_lit 8)))))
                                                          (@Std.ExtHashMap.get?.{0, 0} Nat
                                                            (BitVec
                                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                (instOfNatNat (nat_lit 8))))
                                                            (@instBEqOfDecidableEq.{0} Nat
                                                              instDecidableEqNat)
                                                            instHashableNat
                                                            (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0}
                                                              Nat
                                                              (@instBEqOfDecidableEq.{0} Nat
                                                                instDecidableEqNat)
                                                              instLENat Nat.instLawfulOrderBEq
                                                              Lean.Grind.instIsPreorderNat)
                                                            (@instLawfulHashableOfLawfulBEq.{0} Nat
                                                              (@instBEqOfDecidableEq.{0} Nat
                                                                instDecidableEqNat)
                                                              instHashableNat Nat.instLawfulBEq)
                                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                              ArmFull.Regs
                                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                              ArmFull.instArch_armFull fin)
                                                            q)
                                                          (@Std.ExtHashMap.get?.{0, 0} Nat
                                                            (BitVec
                                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                                (instOfNatNat (nat_lit 8))))
                                                            (@instBEqOfDecidableEq.{0} Nat
                                                              instDecidableEqNat)
                                                            instHashableNat
                                                            (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0}
                                                              Nat
                                                              (@instBEqOfDecidableEq.{0} Nat
                                                                instDecidableEqNat)
                                                              instLENat Nat.instLawfulOrderBEq
                                                              Lean.Grind.instIsPreorderNat)
                                                            (@instLawfulHashableOfLawfulBEq.{0} Nat
                                                              (@instBEqOfDecidableEq.{0} Nat
                                                                instDecidableEqNat)
                                                              instHashableNat Nat.instLawfulBEq)
                                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                              ArmFull.Regs
                                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                              ArmFull.instArch_armFull s)
                                                            q))))))))) :=
  @_root_.IsaWitness.Std.Translate.Proof.storePost_split_phys

theorem splitStore_prefixAbsorb_va :
    ∀ {h : Nat}
      {low high :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)}
      {readVA :
        IsaWitness.Std.State →
          BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) →
            Option.{0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))}
      {lowLane highLane :
        BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) →
          Option.{0} (Fin h)}
      {s fin s' fin' : IsaWitness.Std.State},
      (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))),
          @Eq.{1} (Option.{0} (Fin h)) (lowLane q) (@Option.none.{0} (Fin h)) →
            @Eq.{1}
              (Option.{0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
              (readVA s' q) (readVA s q)) →
        (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (j : Fin h),
            @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.some.{0} (Fin h) j) →
              @Eq.{1}
                (Option.{0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                (readVA fin q)
                (@Option.some.{0}
                  (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                  (@BitVec.extractLsb'
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) (@Fin.val h j))
                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) high))) →
          (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
              (j : Fin h),
              @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.some.{0} (Fin h) j) →
                @Eq.{1}
                  (Option.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                  (readVA fin' q)
                  (@Option.some.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                    (@BitVec.extractLsb'
                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)
                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                        (@Fin.val h j))
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) high))) →
            (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (j : Fin h),
                @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.none.{0} (Fin h)) →
                  @Eq.{1} (Option.{0} (Fin h)) (lowLane q) (@Option.some.{0} (Fin h) j) →
                    @Eq.{1}
                      (Option.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                      (readVA fin q)
                      (@Option.some.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                        (@BitVec.extractLsb'
                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)
                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                            (@Fin.val h j))
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) low))) →
              (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                  (j : Fin h),
                  @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.none.{0} (Fin h)) →
                    @Eq.{1} (Option.{0} (Fin h)) (lowLane q) (@Option.some.{0} (Fin h) j) →
                      @Eq.{1}
                        (Option.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                        (readVA fin' q)
                        (@Option.some.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@BitVec.extractLsb'
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) h)
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                              (@Fin.val h j))
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) low))) →
                (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))),
                    @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.none.{0} (Fin h)) →
                      @Eq.{1} (Option.{0} (Fin h)) (lowLane q) (@Option.none.{0} (Fin h)) →
                        @Eq.{1}
                          (Option.{0}
                            (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                          (readVA fin q) (readVA s q)) →
                  (∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))),
                      @Eq.{1} (Option.{0} (Fin h)) (highLane q) (@Option.none.{0} (Fin h)) →
                        @Eq.{1} (Option.{0} (Fin h)) (lowLane q) (@Option.none.{0} (Fin h)) →
                          @Eq.{1}
                            (Option.{0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            (readVA fin' q) (readVA s' q)) →
                    ∀ (q : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))),
                      @Eq.{1}
                        (Option.{0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                        (readVA fin' q) (readVA fin q) :=
  @_root_.IsaWitness.Std.Translate.Proof.splitStore_prefixAbsorb_va

end IsaWitness.ModelIface.Step.Export.PairRetrySupply
