/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPReads
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairLoad

@[expose] public noncomputable section

/-! Composition of the SIMD register, address and descriptor read footprints for a pair. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

private theorem pairPrefix_reads (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (tail : ∀ acc a, (k acc a).Reads vectorMemoryReads) :
    (pairPrefix mode op rn k).Reads vectorMemoryReads := by
  apply checkFpen_reads vector_access
  exact BtiStep.bumps_reads _ _ (vector_descriptor_reads _ _ _ _ (fun acc =>
      vectorBase_reads rn _ (tail acc)))

theorem vectorExit_reads (mode : VectorPairAddressing) (rn : BitVec 5) (address : BitVec 64) :
    (vectorPairExit mode rn address).Reads vectorMemoryReads := by
  unfold vectorPairExit
  split
  · split
    · refine .setRegs (fun _ _ r r' _ _ => ?_) speSIMDFPTail_reads
      intro l hl
      simp only [spFp, List.mem_singleton] at hl
      subst l
      simp [Loc.copy]
    · refine .setRegs (fun _ _ r r' _ _ => ?_) speSIMDFPTail_reads
      intro l hl
      unfold xFp at hl
      split at hl
      · rename_i hrange
        have hne : rn.toNat ≠ 31 := by omega
        simp only [List.mem_singleton] at hl
        subst l
        simp [writeX64, hne, Loc.copy, set_after, Vector.getElem_setIfInBounds]
      · simp at hl
  · exact speSIMDFPTail_reads

theorem strVectorPair_reads (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) : (strVectorPairProg mode size rn rt rt2 offset).Reads
        vectorMemoryReads :=
  pairPrefix_reads _ _ _ _ fun _ base =>
    .peek (readVectorState rt size.transfer.bits) fun _ =>
    .peek (readVectorState rt2 size.transfer.bits) fun _ =>
    .call (by intros; rfl) fun _ => .call (by intros; rfl) fun _ =>
      vectorExit_reads mode rn (base + offset)

theorem ldrVectorPair_reads (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) :
    (ldrVectorPairProg mode size rn rt rt2 offset unknown).Reads vectorMemoryReads := by
  apply pairPrefix_reads
  intro acc base
  refine .call (by intros; rfl) fun left => .call (by intros; rfl) fun right => ?_
  have write (v w : BitVec size.transfer.bits) :
      (writeVectorPair rt rt2 v w (vectorPairExit mode rn (base + offset))).Reads vectorMemoryReads
          :=
    Prog.thenProg_reads (vectorWrite_reads rt v)
      (Prog.thenProg_reads (vectorWrite_reads rt2 w) (vectorExit_reads mode rn (base + offset)))
  cases unknown
  · exact write left right
  · exact .choose (fun v => .choose (write v))


end IsaWitness.Std.LdstKit
