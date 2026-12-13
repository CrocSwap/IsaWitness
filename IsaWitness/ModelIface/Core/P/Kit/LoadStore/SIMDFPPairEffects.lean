/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairEffects.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPEffects
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairLoad
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

@[expose] public noncomputable section

/-! Static call, choice and register-write bounds of the SIMD/FP pair programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

private theorem pairPrefix_effects (mode : VectorPairAddressing) (load : Bool) (op : MemOp) (rn :
    BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (tail : ∀ acc a, PairEffects mode load (k acc a)) :
    PairEffects mode load (pairPrefix mode op rn k) := by
  have trap : CallKind.fpAccessTrap ∈ (if load then .branchTargetException :: vectorCalls load
      else vectorCalls load) := by cases load <;> decide
  have alignment : CallKind.spAlignmentFault ∈ (if load then
      .branchTargetException :: vectorCalls load
      else vectorCalls load) := by cases load <;> decide
  have descriptor : 769 ∈ pairChoices load := by cases load <;> decide
  unfold pairPrefix accASIMDProg
  refine ProgramEffects.checkFpen trap (ProgramEffects.bumps _ (.choose descriptor (fun seed =>
      ?_)))
  have acc : PairEffects mode load (.peek
      (accASIMD0 op mode.nonTemp (mode.writeback || rn.toNat != 31) seed) (fun v =>
          baseProg rn (k v))) :=
    .peek (fun v => vectorBase_effects alignment rn (k v) (tail v))
  exact ⟨.skip acc.writes, .skip acc.calls, .skip acc.choices⟩

theorem vectorExit_effects (mode : VectorPairAddressing) (load : Bool) (rn : BitVec 5) (address :
    BitVec 64)
    {cs : List CallKind} {ks : List Nat} :
    ProgramEffects (pairWrites mode load) cs ks (vectorPairExit mode rn address) := by
  have spe : ProgramEffects (pairWrites mode load) cs ks speSIMDFPTail :=
    .test (.setRegs (fun l hl => List.mem_append_left _ (List.mem_append_left _ hl)) .done) .done
  unfold vectorPairExit
  split
  · rename_i wb
    split
    · exact .setRegs (fun l hl => by
        simp only [pairWrites, wb, Bool.true_eq, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_append_left _ hl)) spe
    · exact .setRegs (fun l hl => by
        simp only [pairWrites, wb, Bool.true_eq, ↓reduceIte]
        apply List.mem_append_right
        apply List.mem_append_right
        unfold xFp at hl
        split at hl
        · simp only [List.mem_singleton] at hl
          subst l
          exact BtiStep.gpr_mem_allGprs _
        · simp at hl) spe
  · exact spe

theorem strVectorPair_effects (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) : PairEffects mode false (strVectorPairProg mode size rn
        rt rt2 offset) :=
  pairPrefix_effects _ false _ _ _ fun _ base => .peek fun _ => .peek fun _ =>
    .call (fun _ => (by decide : CallKind.write ∈ vectorCalls false)) fun _ =>
    .call (fun _ => (by decide : CallKind.write ∈ vectorCalls false)) fun _ =>
      vectorExit_effects mode false rn (base + offset)

private theorem pairEffects_then {mode : VectorPairAddressing} {p q : Prog}
    (hp : PairEffects mode true p) (hq : PairEffects mode true q) : PairEffects mode true
        (p.thenProg q) :=
  ⟨Prog.thenProg_writes hp.writes hq.writes, Prog.thenProg_calls hp.calls hq.calls,
    Prog.thenProg_choiceSites hp.choices hq.choices⟩

theorem ldrVectorPair_effects (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) :
    PairEffects mode true (ldrVectorPairProg mode size rn rt rt2 offset unknown) := by
  apply pairPrefix_effects
  intro acc base
  have read : CallKind.read ∈ .branchTargetException :: vectorCalls true := by decide
  refine .call (fun _ => read) (fun left => .call (fun _ => read) (fun right => ?_))
  have vw (r : Fin 32) (v : BitVec size.transfer.bits) : PairEffects mode true (SimdReg.writeV r
      (fun _ => v)) :=
    SimdReg.writeV_effects _ _ (List.mem_append_left _ (by simp [vectorWrites])) (by decide)
  have write (v w : BitVec size.transfer.bits) :
      PairEffects mode true (writeVectorPair rt rt2 v w (vectorPairExit mode rn (base + offset))) :=
    pairEffects_then (vw rt v) (pairEffects_then (vw rt2 w) (vectorExit_effects mode true rn (base +
        offset)))
  cases unknown
  · exact write left right
  · exact .choose (by decide) (fun v => .choose (by decide) (write v))


end IsaWitness.Std.LdstKit
