/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.DecodeLocal

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
private def contiguousAt (tgx : TGx) (level : Int) (d : BitVec 64) : BitVec 1 :=
  if (tgx == .TGx_64KB && level == 1) then 0#1
  else if (tgx == .TGx_16KB && level == 1) then 0#1
  else if (tgx == .TGx_4KB && level == 0) then 0#1
  else BitVec.ofBool (d.getLsbD 52)

-- CORE: the descriptor bit and the granule exceptions agree across Int and Nat levels.
theorem contig_ok : StContig := by
  intro s s0 va c wp0 w hyp d L
  have granule : w.tgx = c.tgx := (congrArg Prod.fst hyp.proj).trans hyp.facts.tgx.symm
  refine ⟨contiguousAt w.tgx L d, ?_, ?_⟩
  · intro t _
    have bit := Decode.singletonAccess d 52 (by decide)
    simp only [AArch64_ContiguousBit, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, bit,
      contiguousAt, Pure.pure, EStateM.pure]
  · intro n h
    subst L
    have intZero : (n : Int) = 0 ↔ n = 0 := by omega
    have intOne : (n : Int) = 1 ↔ n = 1 := by omega
    have toBool (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
      cases b <;> rfl
    rw [granule]
    cases hG : c.tgx <;> by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;>
      simp (config := {decide := true}) [contiguousAt, Cfg.contiguous, isG64, isG16, isG4, hG,
        intZero, intOne, BitVec.testBit_toNat, h0, h1, toBool] <;> rfl


end IsaWitness.Std.Translate.Proof
