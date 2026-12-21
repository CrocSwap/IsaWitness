/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1094
public import ArmFull.Fn.M1122
public import ArmFull.Fn.M1137
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryLoadTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.PairTerminal
set_option autoImplicit false

theorem memRead2_pair_quantity_normal_or_fault_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR →
            Eq.{1} ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.false →
              IsaWitness.Std.Mem.Store.MemPremises s →
                Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat)) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    Eq.{1}
                        (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian acc.acctype)
                          s)
                        (Option.some.{0} Bool.false) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          Membership.mem.{0, 0}
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc
                                    (IsaWitness.Std.Mem.Store.isAligned va
                                      (HDiv.hDiv.{0, 0, 0} n (2 : Nat))))
                                  va).alts
                              alt →
                            ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                              Eq.{1} alt.outcome
                                  (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                                And
                                  (∀ (i : Nat),
                                    LT.lt.{0} i n →
                                      Eq.{1}
                                        (IsaWitness.Std.Translate.isMMIO
                                          (HAdd.hAdd.{0, 0, 0} pa i))
                                        Bool.false)
                                  (And
                                    (LE.le.{0} (HAdd.hAdd.{0, 0, 0} pa n)
                                      (HPow.hPow.{0, 0, 0} (2 : Nat) (56 : Nat)))
                                    (IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
                                      { regs := s.regs, choiceState := s.choiceState,
                                        choiceOcc := s.choiceOcc,
                                        mem :=
                                          IsaWitness.Std.Translate.applyUpdate c.ee s.mem
                                            alt.update,
                                        tags := s.tags, cycleCount := s.cycleCount,
                                        sailOutput := s.sailOutput, events := s.events }))) →
                        IsaWitness.Std.Translate.Proof.DataAbortEntryWith terminal s acc →
                          Or
                            (Exists.{1} fun (value : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))) =>
                              Exists.{1}
                                fun
                                  (final :
                                    Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                                And
                                  (Eq.{1}
                                    (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false s)
                                    (EStateM.Result.ok.{0} value final))
                                  (Eq.{1} final.regs s.regs))
                            (Exists.{1}
                              fun
                                (final :
                                  Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource) =>
                              And
                                (Eq.{1}
                                  (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false s)
                                  (EStateM.Result.error.{0}
                                    (Sail.Error.User
                                      (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                    final))
                                (terminal final)) :=
  @_root_.IsaWitness.Std.Translate.Proof.memRead2_pair_quantity_normal_or_fault_with_terminal

theorem read2_alignedPairCross_with_terminal_R :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State} (R : Prop) {va : BitVec (64 : Nat)} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat)) →
              Eq.{1} (IsaWitness.Std.Mem.Store.isAligned va (HDiv.hDiv.{0, 0, 0} n (2 : Nat)))
                  Bool.true →
                Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                  Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR →
                    Eq.{1}
                        (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian acc.acctype)
                          s)
                        (Option.some.{0} Bool.false) →
                      ∀ (Stable : IsaWitness.Std.State → Prop),
                        (∀ (t : IsaWitness.Std.State),
                            IsaWitness.Std.Translate.Proof.Frame s t →
                              IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                (ArmFull.Functions.AArch64_MemSingle_read va
                                  (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true)
                                t
                                fun
                                  (x :
                                    BitVec
                                      (HMul.hMul.{0, 0, 0} (IsaWitness.Std.Mem.Store.readHalf n)
                                        (8 : Nat)))
                                  (u : IsaWitness.Std.State) =>
                                And (Eq.{1} u.regs s.regs) (Stable u)) →
                          (∀ (t : IsaWitness.Std.State),
                              Eq.{1} t.regs s.regs →
                                Stable t →
                                  IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                    (ArmFull.Functions.AArch64_MemSingle_read
                                      (Sail.BitVec.addInt va
                                        (Nat.cast.{0} (IsaWitness.Std.Mem.Store.readHalf n)))
                                      (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true)
                                    t
                                    fun
                                      (x :
                                        BitVec
                                          (HMul.hMul.{0, 0, 0}
                                            (IsaWitness.Std.Mem.Store.readHalf n) (8 : Nat)))
                                      (u : IsaWitness.Std.State) =>
                                    And (Eq.{1} u.regs s.regs) R) →
                            IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                              (ArmFull.Functions.Mem_read__2 va n acc Bool.true Bool.false) s
                              fun (x : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat)))
                                (t : IsaWitness.Std.State) =>
                              And (Eq.{1} t.regs s.regs) R :=
  @_root_.IsaWitness.Std.Translate.Proof.read2_alignedPairCross_with_terminal_R

theorem set2_alignedPairCross_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR →
              ∀ (v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))),
                Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat)) →
                  Eq.{1} (IsaWitness.Std.Mem.Store.isAligned va (HDiv.hDiv.{0, 0, 0} n (2 : Nat)))
                      Bool.true →
                    Not (IsaWitness.Std.Mem.Store.inQuantity16 va n) →
                      Eq.{1}
                          (IsaWitness.Std.Translate.runVal
                            (ArmFull.Functions.BigEndian acc.acctype) s)
                          (Option.some.{0} Bool.false) →
                        ∀ (Stable : IsaWitness.Std.State → Prop),
                          (∀
                              (value :
                                BitVec
                                  (HMul.hMul.{0, 0, 0} (IsaWitness.Std.Mem.Store.readHalf n)
                                    (8 : Nat)))
                              (t : IsaWitness.Std.State),
                              IsaWitness.Std.Translate.Proof.Frame s t →
                                (∀ (j : Nat),
                                    LT.lt.{0} j (IsaWitness.Std.Mem.Store.readHalf n) →
                                      Eq.{1}
                                        (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) j)
                                          (8 : Nat) value)
                                        (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) j)
                                          (8 : Nat) v)) →
                                  IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                    (ArmFull.Functions.AArch64_MemSingle_set__1 va
                                      (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true
                                      Bool.false value)
                                    t fun (x : Unit) (u : IsaWitness.Std.State) =>
                                    And (Eq.{1} u.regs s.regs) (Stable u)) →
                            (∀
                                (value :
                                  BitVec
                                    (HMul.hMul.{0, 0, 0} (IsaWitness.Std.Mem.Store.readHalf n)
                                      (8 : Nat)))
                                (t : IsaWitness.Std.State),
                                Eq.{1} t.regs s.regs →
                                  Stable t →
                                    IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                      (ArmFull.Functions.AArch64_MemSingle_set__1
                                        (Sail.BitVec.addInt va
                                          (Nat.cast.{0} (IsaWitness.Std.Mem.Store.readHalf n)))
                                        (IsaWitness.Std.Mem.Store.readHalf n) acc Bool.true
                                        Bool.false value)
                                      t fun (x : Unit) (t : IsaWitness.Std.State) =>
                                      Eq.{1} t.regs s.regs) →
                              IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                (ArmFull.Functions.Mem_set__2 va n acc Bool.true Bool.false v) s
                                fun (x : Unit) (t : IsaWitness.Std.State) => Eq.{1} t.regs s.regs :=
  @_root_.IsaWitness.Std.Translate.Proof.set2_alignedPairCross_with_terminal

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.PairTerminal
