/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0216
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1093
public import ArmFull.Fn.M1122
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1197
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.LoadDataDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryLoadTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryLoadTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem memRead2_data_quantity_fault_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor},
      IsaWitness.Std.Mem.Store.MemPremises s →
        Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
            (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
              (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                  (@Eq.{1} Nat n
                    (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
          @Eq.{1} Bool
              (((@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType acc.acctype
                        ArmFull.AccessType.AccessType_ASIMD).and
                    (@BEq.beq.{0} Nat (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))).and
                (@ArmFull.Functions.IsAligned__1
                  (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                  (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8)))))
              Bool.false →
            ∀ (pair : Bool),
              (∀ (t : IsaWitness.Std.State),
                  IsaWitness.Std.Translate.Proof.Frame s t →
                    @IsaWitness.Std.Translate.Proof.Runs Bool
                      (@ite.{1} (ArmFull.SailM Bool)
                        (@Eq.{1} Bool
                          (@ArmFull.Functions.IsAligned__1
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                              (@ite.{1} Int (@Eq.{1} Bool pair Bool.true)
                                (instDecidableEqBool pair Bool.true)
                                (@Nat.cast.{0} Int instNatCastInt
                                  (Sail.Int.toNatChecked
                                    ((@Nat.cast.{0} Int instNatCastInt n).ediv
                                      (@OfNat.ofNat.{0} Int (nat_lit 2)
                                        (@instOfNat (nat_lit 2))))))
                                (@Nat.cast.{0} Int instNatCastInt n))).not
                          Bool.true)
                        (instDecidableEqBool
                          (@ArmFull.Functions.IsAligned__1
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                              (@ite.{1} Int (@Eq.{1} Bool pair Bool.true)
                                (instDecidableEqBool pair Bool.true)
                                (@Nat.cast.{0} Int instNatCastInt
                                  (Sail.Int.toNatChecked
                                    ((@Nat.cast.{0} Int instNatCastInt n).ediv
                                      (@OfNat.ofNat.{0} Int (nat_lit 2)
                                        (@instOfNat (nat_lit 2))))))
                                (@Nat.cast.{0} Int instNatCastInt n))).not
                          Bool.true)
                        (ArmFull.Functions.AArch64_UnalignedAccessFaults acc va
                          (@Nat.cast.{0} Int instNatCastInt n))
                        (@Pure.pure.{0, 0} ArmFull.SailM
                          (@Applicative.toPure.{0, 0} ArmFull.SailM
                            (@Monad.toApplicative.{0, 0} ArmFull.SailM
                              (@EStateM.instMonad.{0} (Sail.Error ArmFull.exception)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull))))
                          Bool Bool.false))
                      t fun (b : Bool) (u : IsaWitness.Std.State) =>
                      And (@Eq.{1} Bool b Bool.false) (IsaWitness.Std.Translate.Proof.Frame t u)) →
                IsaWitness.Std.Mem.Store.inQuantity16 va n →
                  (∀ (st : IsaWitness.Std.State),
                      IsaWitness.Std.Translate.Proof.Frame s st →
                        @Exists.{1} ArmFull.AddressDescriptor
                          fun (ad : ArmFull.AddressDescriptor) =>
                          @Exists.{1}
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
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
                                (ArmFull.Functions.AArch64_TranslateAddress va acc
                                  (@ArmFull.Functions.IsAligned__1
                                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    va
                                    (@ite.{1} Int (@Eq.{1} Bool pair Bool.true)
                                      (instDecidableEqBool pair Bool.true)
                                      (@Nat.cast.{0} Int instNatCastInt
                                        (Sail.Int.toNatChecked
                                          ((@Nat.cast.{0} Int instNatCastInt n).ediv
                                            (@OfNat.ofNat.{0} Int (nat_lit 2)
                                              (@instOfNat (nat_lit 2))))))
                                      (@Nat.cast.{0} Int instNatCastInt n)))
                                  (@Nat.cast.{0} Int instNatCastInt n) st)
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
                                    (terminal final)))) →
                    @Exists.{1}
                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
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
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
                          (ArmFull.Functions.Mem_read__2 va n acc pair Bool.false s)
                          (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                            (BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            (@Sail.Error.User ArmFull.exception
                              (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                            final))
                        (terminal final) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_data_quantity_fault_taken_with_terminal

theorem memRead_quantity_translationFault_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Or (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_GPR)
            (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_ASIMD) →
          @Eq.{1} Bool
              (((@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType acc.acctype
                        ArmFull.AccessType.AccessType_ASIMD).and
                    (@BEq.beq.{0} Nat (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))).and
                (@ArmFull.Functions.IsAligned__1
                  (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                  (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8)))))
              Bool.false →
            Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (Or
                      (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (@Eq.{1} Nat n
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
              IsaWitness.Std.Translate.Proof.ReadAlignmentGuard s va n acc →
                IsaWitness.Std.Mem.Store.inQuantity16 va n →
                  IsaWitness.Std.Mem.Store.MemPremises s →
                    (∀ (alt : IsaWitness.Std.Translate.Alt),
                        @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                            (List.{0} IsaWitness.Std.Translate.Alt)
                            (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                            (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc
                                  (@ArmFull.Functions.IsAligned__1
                                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    va (@Nat.cast.{0} Int instNatCastInt n)))
                                va).alts
                            alt →
                          @Exists.{1} IsaWitness.Std.Translate.FaultKind
                            fun (kind : IsaWitness.Std.Translate.FaultKind) =>
                            @Exists.{1} Nat fun (level : Nat) =>
                              @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                (IsaWitness.Std.Translate.Outcome.fault kind level)) →
                      IsaWitness.Std.Translate.Proof.DataAbortEntryWith terminal s acc →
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
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    n
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                      (instOfNatNat (nat_lit 8))))))
                              (ArmFull.Functions.Mem_read va n acc s)
                              (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull)
                                (BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    n
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                (@Sail.Error.User ArmFull.exception
                                  (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                final))
                            (terminal final) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead_quantity_translationFault_taken_with_terminal

theorem memSingleRead_dataChunk_normal_or_fault_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
            (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
              (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                  (@Eq.{1} Nat n
                    (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
          IsaWitness.Std.Mem.Store.DataLoadAcc acc →
            ∀ (aligned : Bool),
              IsaWitness.Std.Mem.Store.inQuantity16 va n →
                IsaWitness.Std.Mem.Store.MemPremises s →
                  (@Eq.{1} Bool ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.true →
                      @Eq.{1} Bool aligned Bool.true) →
                    (∀ (alt : IsaWitness.Std.Translate.Alt),
                        @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                            (List.{0} IsaWitness.Std.Translate.Alt)
                            (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                            (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc aligned) va).alts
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
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                        (instOfNatNat (nat_lit 56)))))
                                  (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull s)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull s)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull s)
                                      (IsaWitness.Std.Translate.applyUpdate c.ee
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s)
                                        alt.update)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState.tags
                                        ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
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
                      IsaWitness.Std.Translate.Proof.DataAbortEntryWith terminal s acc →
                        Or
                          (@IsaWitness.Std.Translate.Proof.Runs
                            (BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            (ArmFull.Functions.AArch64_MemSingle_read va n acc aligned) s
                            (IsaWitness.Std.Mem.Store.ReadPost s
                              (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc aligned) va)
                              c.ee n))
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
                                (ArmFull.Functions.AArch64_MemSingle_read va n acc aligned s)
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
                              (terminal final)) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSingleRead_dataChunk_normal_or_fault_with_terminal

theorem translateData_fault_taken_with_terminal :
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
              IsaWitness.Std.Translate.Proof.DataAbortEntryWith terminal s acc →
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
                                (terminal final))) :=
  @_root_.IsaWitness.Std.Translate.Proof.translateData_fault_taken_with_terminal

theorem memSingleRead_fault_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (terminal : IsaWitness.Std.State → Prop)
      (s : IsaWitness.Std.State)
      (va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) (n : Nat)
      (acc : ArmFull.AccessDescriptor) (aligned pair : Bool),
      Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
          (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
            (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                (@Eq.{1} Nat n
                  (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
        IsaWitness.Std.Mem.Store.inQuantity16 va n →
          @Eq.{1} Bool
              (IsaWitness.Std.featureAt
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                ArmFull.Feature.FEAT_LSE2)
              Bool.true →
            @Eq.{1} Bool
                (IsaWitness.Std.featureAt
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                  ArmFull.Feature.FEAT_MTE2)
                Bool.false →
              (∀ (st : IsaWitness.Std.State),
                  IsaWitness.Std.Translate.Proof.Frame s st →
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
                              (@Nat.cast.{0} Int instNatCastInt n) st)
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
                                (terminal final)))) →
                @Exists.{1}
                  (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                  fun
                    (final :
                      @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull) =>
                  And
                    (@Eq.{1}
                      (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        (BitVec
                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
                      (ArmFull.Functions.AArch64_MemSingle_read__1 va n acc aligned pair s)
                      (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        (BitVec
                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                        (@Sail.Error.User ArmFull.exception
                          (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                        final))
                    (terminal final) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSingleRead_fault_taken_with_terminal

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
