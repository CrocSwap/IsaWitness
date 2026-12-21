/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1094
public import ArmFull.Fn.M1138
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryCrossTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdHalvesTerminal

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.SimdHalvesTerminal
set_option autoImplicit false

theorem set2_simdHalves_normal_or_taken_with_terminal :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {terminal : IsaWitness.Std.State → Prop}
      {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor}
      {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.StoreAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            ∀ (pair : Bool),
              Eq.{1} (HMod.hMod.{0, 0, 0} va.toNat (8 : Nat)) (0 : Nat) →
                Eq.{1} acc.acctype ArmFull.AccessType.AccessType_ASIMD →
                  Eq.{1}
                      (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian acc.acctype) s)
                      (Option.some.{0} Bool.false) →
                    ∀ (v : BitVec (128 : Nat)) (Stable : IsaWitness.Std.State → Prop),
                      (∀ (value : BitVec (64 : Nat)) (t : IsaWitness.Std.State),
                          IsaWitness.Std.Translate.Proof.Frame s t →
                            (∀ (j : Nat),
                                LT.lt.{0} j (8 : Nat) →
                                  Eq.{1}
                                    (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) j) (8 : Nat)
                                      value)
                                    (BitVec.extractLsb' (HMul.hMul.{0, 0, 0} (8 : Nat) j) (8 : Nat)
                                      v)) →
                              IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                (ArmFull.Functions.AArch64_MemSingle_set__1 va (8 : Nat) acc
                                  (ArmFull.Functions.IsAligned__1 va
                                    (ite.{1} (Eq.{1} pair Bool.true) (8 : Int) (16 : Int)))
                                  pair value)
                                t fun (x : Unit) (u : IsaWitness.Std.State) =>
                                And (Eq.{1} u.regs s.regs) (Stable u)) →
                        (∀ (value : BitVec (64 : Nat)) (t : IsaWitness.Std.State),
                            Eq.{1} t.regs s.regs →
                              Stable t →
                                IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                                  (ArmFull.Functions.AArch64_MemSingle_set__1
                                    (Sail.BitVec.addInt va (8 : Int)) (8 : Nat) acc
                                    (ArmFull.Functions.IsAligned__1 va
                                      (ite.{1} (Eq.{1} pair Bool.true) (8 : Int) (16 : Int)))
                                    pair value)
                                  t fun (x : Unit) (t : IsaWitness.Std.State) =>
                                  Eq.{1} t.regs s.regs) →
                          IsaWitness.Std.Translate.Proof.NormalOrTakenWith terminal
                            (ArmFull.Functions.Mem_set__2 va (16 : Nat) acc pair Bool.false v) s
                            fun (x : Unit) (t : IsaWitness.Std.State) => Eq.{1} t.regs s.regs :=
  @_root_.IsaWitness.Std.Translate.Proof.set2_simdHalves_normal_or_taken_with_terminal

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.SimdHalvesTerminal
