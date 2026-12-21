/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M0253
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1094
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryStoreTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem memSet2_data_quantity_fault_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            @Eq.{1} Bool
                (((@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType acc.acctype
                          ArmFull.AccessType.AccessType_ASIMD).and
                      (@BEq.beq.{0} Nat (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) n
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))).and
                  (@ArmFull.Functions.IsAligned__1
                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                    (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8)))))
                Bool.false →
              ∀
                (v :
                  BitVec
                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                (pair : Bool),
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
                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                          (instOfNatNat (nat_lit 64)))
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
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull)
                                            Unit)
                                          (ArmFull.Functions.AArch64_Abort va ad.fault u)
                                          (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull)
                                            Unit
                                            (@Sail.Error.User ArmFull.exception
                                              (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                            final))
                                        (terminal final)))) →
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
                                Unit)
                              (ArmFull.Functions.Mem_set__2 va n acc pair Bool.false v s)
                              (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                  ArmFull.instArch_armFull)
                                Unit
                                (@Sail.Error.User ArmFull.exception
                                  (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                final))
                            (terminal final) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSet2_data_quantity_fault_taken_with_terminal

theorem memSingleSet_fault_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (terminal : IsaWitness.Std.State → Prop)
      (s : IsaWitness.Std.State)
      (va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) (n : Nat)
      (acc : ArmFull.AccessDescriptor) (aligned pair : Bool)
      (value :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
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
                        Unit)
                      (ArmFull.Functions.AArch64_MemSingle_set__1 va n acc aligned pair value s)
                      (@EStateM.Result.error.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        Unit
                        (@Sail.Error.User ArmFull.exception
                          (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                        final))
                    (terminal final) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSingleSet_fault_taken_with_terminal

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal
