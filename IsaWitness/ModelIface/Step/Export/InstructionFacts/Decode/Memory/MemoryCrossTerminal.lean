/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M0216
public import ArmFull.Fn.M1122
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryCrossTerminal
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem memRead2_byteCross_of_guard_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} {n : Nat},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            (∀ (t : IsaWitness.Std.State),
                IsaWitness.Std.Translate.Proof.Frame s t →
                  @IsaWitness.Std.Translate.Proof.Runs Bool
                    (ArmFull.Functions.AArch64_UnalignedAccessFaults acc va
                      (@Nat.cast.{0} Int instNatCastInt n))
                    t fun (b : Bool) (u : IsaWitness.Std.State) =>
                    And (@Eq.{1} Bool b Bool.false) (IsaWitness.Std.Translate.Proof.Frame t u)) →
              Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (Or
                      (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (@Eq.{1} Nat n
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))) →
                ∀ (pair : Bool),
                  @Eq.{1} Bool
                      (@ArmFull.Functions.IsAligned__1
                        (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                        (@ite.{1} Int (@Eq.{1} Bool pair Bool.true)
                          (instDecidableEqBool pair Bool.true)
                          (@Nat.cast.{0} Int instNatCastInt
                            (Sail.Int.toNatChecked
                              ((@Nat.cast.{0} Int instNatCastInt n).ediv
                                (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2))))))
                          (@Nat.cast.{0} Int instNatCastInt n)))
                      Bool.false →
                    Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                      @Eq.{1} Bool
                          (((@BEq.beq.{0} ArmFull.AccessType ArmFull.instBEqAccessType acc.acctype
                                    ArmFull.AccessType.AccessType_ASIMD).and
                                (@BEq.beq.{0} Nat
                                  (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) n
                                  (@OfNat.ofNat.{0} Nat (nat_lit 16)
                                    (instOfNatNat (nat_lit 16))))).and
                            (@ArmFull.Functions.IsAligned__1
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                              (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8)))))
                          Bool.false →
                        ∀
                          (Valid :
                            Nat →
                              ArmFull.Regs →
                                @Std.ExtHashMap.{0, 0} Nat
                                    (BitVec
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8))))
                                    (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                    instHashableNat →
                                  Prop),
                          Valid (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull s)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull s) →
                            (∀ (i : Nat),
                                @LT.lt.{0} Nat instLTNat i n →
                                  ∀ (aligned : Bool) (t : IsaWitness.Std.State),
                                    @Eq.{1} ArmFull.Regs
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull t)
                                        (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          ArmFull.Regs
                                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                          ArmFull.instArch_armFull s) →
                                      Valid i
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull t)
                                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                            ArmFull.Regs
                                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                            ArmFull.instArch_armFull t) →
                                        @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                                          (BitVec
                                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                              (@instHMul.{0} Nat instMulNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                (instOfNatNat (nat_lit 1)))
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))))
                                          terminal
                                          (ArmFull.Functions.AArch64_MemSingle_read
                                            (@HAdd.hAdd.{0, 0, 0}
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (@instHAdd.{0}
                                                (BitVec
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64))))
                                                (@BitVec.instAdd
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64)))))
                                              va
                                              (BitVec.ofNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64)))
                                                i))
                                            (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                              (instOfNatNat (nat_lit 1)))
                                            acc aligned)
                                          t
                                          fun
                                            (x :
                                              BitVec
                                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                  (@instHMul.{0} Nat instMulNat)
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                    (instOfNatNat (nat_lit 1)))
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
                                            (Valid
                                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                (@instHAdd.{0} Nat instAddNat) i
                                                (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                  (instOfNatNat (nat_lit 1))))
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull u)
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull u))) →
                              @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                                (BitVec
                                  (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                    n
                                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                                terminal (ArmFull.Functions.Mem_read__2 va n acc pair Bool.false) s
                                fun
                                  (x :
                                    BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                  (t : IsaWitness.Std.State) =>
                                And
                                  (@Eq.{1} ArmFull.Regs
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull t)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull s))
                                  (Valid n
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull t)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull t)) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_byteCross_of_guard_with_terminal

theorem memSet2_byteCross_indexed :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        @Eq.{1} (ArmFull.SailM Bool) (ArmFull.Functions.BigEndian acc.acctype)
            (ArmFull.Functions.BigEndian ArmFull.AccessType.AccessType_GPR) →
          IsaWitness.Std.Mem.Store.MemPremises s →
            (∀ (t : IsaWitness.Std.State),
                IsaWitness.Std.Translate.Proof.Frame s t →
                  @IsaWitness.Std.Translate.Proof.Runs Bool
                    (ArmFull.Functions.AArch64_UnalignedAccessFaults acc va
                      (@Nat.cast.{0} Int instNatCastInt n))
                    t fun (b : Bool) (u : IsaWitness.Std.State) =>
                    And (@Eq.{1} Bool b Bool.false) (IsaWitness.Std.Translate.Proof.Frame t u)) →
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
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))),
                  Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (Or
                        (@Eq.{1} Nat n
                          (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (Or
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@Eq.{1} Nat n
                            (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))) →
                    ∀ (pair : Bool),
                      @Eq.{1} Bool
                          (@ArmFull.Functions.IsAligned__1
                            (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) va
                            (@ite.{1} Int (@Eq.{1} Bool pair Bool.true)
                              (instDecidableEqBool pair Bool.true)
                              (@Nat.cast.{0} Int instNatCastInt
                                (Sail.Int.toNatChecked
                                  ((@Nat.cast.{0} Int instNatCastInt n).ediv
                                    (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2))))))
                              (@Nat.cast.{0} Int instNatCastInt n)))
                          Bool.false →
                        Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                          @Eq.{1} (Option.{0} Bool)
                              (@IsaWitness.Std.Translate.runVal Bool
                                (ArmFull.Functions.BigEndian acc.acctype) s)
                              (@Option.some.{0} Bool Bool.false) →
                            ∀ (Stable : Nat → IsaWitness.Std.State → Prop),
                              Stable (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                  s →
                                (∀ (a b : IsaWitness.Std.State) (i : Nat),
                                    IsaWitness.Std.Translate.Proof.Frame a b →
                                      Stable i a → Stable i b) →
                                  (∀ (k : Nat) (a : IsaWitness.Std.State) (i : Nat),
                                      Stable i a → Stable i (IsaWitness.Std.bumpState k a)) →
                                    (∀ (i : Nat),
                                        @LT.lt.{0} Nat instLTNat i n →
                                          ∀ (aligned : Bool)
                                            (value :
                                              BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))
                                            (t : IsaWitness.Std.State),
                                            @Eq.{1} ArmFull.Regs
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull t)
                                                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                                  ArmFull.Regs
                                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                  ArmFull.instArch_armFull s) →
                                              Stable i t →
                                                @Eq.{1}
                                                    (BitVec
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8))))
                                                    (@BitVec.extractLsb'
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                                        (instOfNatNat (nat_lit 0)))
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      value)
                                                    (@BitVec.extractLsb'
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat) n
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8))))
                                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                        (@instHMul.{0} Nat instMulNat)
                                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                          (instOfNatNat (nat_lit 8)))
                                                        i)
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                        (instOfNatNat (nat_lit 8)))
                                                      v) →
                                                  @IsaWitness.Std.Translate.Proof.NormalOrTakenWith
                                                    Unit terminal
                                                    (ArmFull.Functions.AArch64_MemSingle_set
                                                      (@HAdd.hAdd.{0, 0, 0}
                                                        (BitVec
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                            (instOfNatNat (nat_lit 64))))
                                                        (BitVec
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                            (instOfNatNat (nat_lit 64))))
                                                        (BitVec
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                            (instOfNatNat (nat_lit 64))))
                                                        (@instHAdd.{0}
                                                          (BitVec
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                              (instOfNatNat (nat_lit 64))))
                                                          (@BitVec.instAdd
                                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                              (instOfNatNat (nat_lit 64)))))
                                                        va
                                                        (BitVec.ofNat
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                            (instOfNatNat (nat_lit 64)))
                                                          i))
                                                      (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                        (instOfNatNat (nat_lit 1)))
                                                      acc aligned value)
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
                                                      (Stable
                                                        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                                          (@instHAdd.{0} Nat instAddNat) i
                                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                            (instOfNatNat (nat_lit 1))))
                                                        u)) →
                                      @IsaWitness.Std.Translate.Proof.NormalOrTakenWith Unit
                                        terminal
                                        (ArmFull.Functions.Mem_set__2 va n acc pair Bool.false v) s
                                        fun (x : Unit) (t : IsaWitness.Std.State) =>
                                        And
                                          (@Eq.{1} ArmFull.Regs
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull t)
                                            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                              ArmFull.Regs
                                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                              ArmFull.instArch_armFull s))
                                          (Stable
                                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                              (@instHAdd.{0} Nat instAddNat)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                (instOfNatNat (nat_lit 1)))
                                              (@HSub.hSub.{0, 0, 0} Nat Nat Nat
                                                (@instHSub.{0} Nat instSubNat) n
                                                (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                  (instOfNatNat (nat_lit 1)))))
                                            t) :=
  @_root_.IsaWitness.Std.Translate.Proof.memSet2_byteCross_indexed

theorem normalOrTakenWith_of_run :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop} {α : Type}
      {act : ArmFull.SailM α} {s : IsaWitness.Std.State} {P : α → IsaWitness.Std.State → Prop},
      @IsaWitness.Std.Translate.Proof.Runs α act s P →
        @IsaWitness.Std.Translate.Proof.NormalOrTakenWith α terminal act s P :=
  @_root_.IsaWitness.Std.Translate.Proof.normalOrTakenWith_of_run

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryCrossTerminal
