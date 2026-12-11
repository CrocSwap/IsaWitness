/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.Binding
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.Branch.ImmediateDecode.Defs
import all IsaWitness.Std.Forms.Branch.ImmediateDecode.Defs

@[expose] public section

/-! Shared exact decoder dispatch and encoding for B and BL. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

private theorem highMask (linked : Bool) (imm : BitVec 26) :
    immediateWord linked imm &&& 0xfc000000#32 = (if linked then 0x94000000#32 else 0x14000000#32) := by
  cases linked
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [immediateWord, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega

private theorem immSlice (linked : Bool) (imm : BitVec 26) :
    (immediateWord linked imm).extractLsb' 0 26 = imm := by
  unfold immediateWord
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_eq_self]

private theorem topRoute (linked : Bool) (imm : BitVec 26) (pc : Int) (s : IsaWitness.Std.State)
    (real : Type) [SailReal real] :
    __DecodeA64 (real := real) pc (immediateWord linked imm) s = __DecodeA64_BranchExcSys pc (immediateWord linked imm) s := by
  let w := immediateWord linked imm
  have reject (c : BitVec 4) (h : c.getLsbD 3 = false) : (w.extractLsb 28 25 == c) = false := by
    apply rejectSlice w c (lo := 25) (hi := 28) (bit := 28) (by decide) (by decide)
    cases linked <;> simp (config := {decide := true}) only [w, immediateWord, BitVec.getLsbD_append, h, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hg : w.extractLsb 28 26 = 5#3 := by
    have h := highMask linked imm
    cases linked
    · exact sliceOfMask (lo := 26) (len := 3) h (by decide)
    · exact sliceOfMask (lo := 26) (len := 3) h (by decide)
  change __DecodeA64 (real := real) pc w s = __DecodeA64_BranchExcSys pc w s
  simp (config := {decide := true}) only [__DecodeA64, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    reject 0#4 (by decide), reject 1#4 (by decide), reject 2#4 (by decide), reject 3#4 (by decide),
    hg, BitVec.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- CORE: all earlier BranchExcSys tags set bit 30; both immediate branch encodings clear it.
private theorem branchRoute (linked : Bool) (imm : BitVec 26) (pc : Int) (s : IsaWitness.Std.State)
    (ready : (Register.SEE.get s.regs <b (if linked then 68 else 67)) = true) :
    __DecodeA64_BranchExcSys pc (immediateWord linked imm) s =
      if linked then decode_bl_aarch64_instrs_branch_unconditional_immediate imm 1#1
        { s with regs := Register.SEE.set 68 s.regs }
      else decode_b_uncond_aarch64_instrs_branch_unconditional_immediate imm 0#1
        { s with regs := Register.SEE.set 67 s.regs } := by
  let w := immediateWord linked imm
  have r22 : (w.extractLsb 31 10 == 0b1101010100000011001000#22) = false := by
    apply rejectSlice w _ (lo := 10) (hi := 31) (bit := 30) (by decide) (by decide)
    cases linked <;> simp (config := {decide := true}) only [w, immediateWord, BitVec.getLsbD_append, Bool.false_eq_true, ↓reduceIte, Bool.false_ne_true]
  have rw1 : (w == 0b11010101000000000100000001011111#32) = false := by
    apply rejectWord w _ 30
    cases linked <;> simp (config := {decide := true}) only [w, immediateWord, BitVec.getLsbD_append, Bool.false_eq_true, ↓reduceIte, Bool.false_ne_true]
  have rw2 : (w == 0b11010101000000000100000010011111#32) = false := by
    apply rejectWord w _ 30
    cases linked <;> simp (config := {decide := true}) only [w, immediateWord, BitVec.getLsbD_append, Bool.false_eq_true, ↓reduceIte, Bool.false_ne_true]
  have hg : w.extractLsb 31 26 = (if linked then 37#6 else 5#6) := by
    have h := highMask linked imm
    cases linked <;> exact sliceOfMask (lo := 26) (len := 6) h (by decide)
  have ho : w.extractLsb' 31 1 = (if linked then 1#1 else 0#1) := by
    have h := highMask linked imm
    cases linked <;> exact sliceOfMask (lo := 31) (len := 1) h (by decide)
  have hm : w.extractLsb' 0 26 = imm := immSlice linked imm
  change __DecodeA64_BranchExcSys pc w s = _
  cases linked <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at ready <;>
    simp (config := {decide := true}) only [__DecodeA64_BranchExcSys, Sail.BitVec.castWidth_eq,
      Sail.BitVec.extractLsb, Sail.BitVec.slice, r22, rw1, rw2, hg, ho, hm, ready, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte, PreSail.readReg_apply,
      PreSail.writeReg_apply, pure, EStateM.pure, bind, EStateM.bind]
  all_goals rfl

theorem immediate_injective (linked : Bool) : Function.Injective (immediateWord linked) := by
  intro x y h
  simpa only [immSlice] using congrArg (fun word : BitVec 32 => word.extractLsb' 0 26) h

theorem immediate_onto (linked : Bool) (word : BitVec 32)
    (h : word &&& 0xfc000000#32 = (if linked then 0x94000000#32 else 0x14000000#32)) :
    ∃ imm, immediateWord linked imm = word := by
  refine ⟨word.extractLsb' 0 26, ?_⟩
  cases linked
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
    simp only [immediateWord, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at hb ⊢
    iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
    omega

theorem immediate_mask (linked : Bool) (imm : BitVec 26) :
    immediateWord linked imm &&& 0xfc000000#32 = (if linked then 0x94000000#32 else 0x14000000#32) :=
  highMask linked imm

theorem bindingB (imm : BitVec 26) :
    Binding (immediateWord false imm) 67 (decode_b_uncond_aarch64_instrs_branch_unconditional_immediate imm 0#1) := by
  constructor
  intro real _ pc s ready
  rw [topRoute false imm pc s real]
  exact branchRoute false imm pc s ready

theorem bindingBL (imm : BitVec 26) :
    Binding (immediateWord true imm) 68 (decode_bl_aarch64_instrs_branch_unconditional_immediate imm 1#1) := by
  constructor
  intro real _ pc s ready
  rw [topRoute true imm pc s real]
  exact branchRoute true imm pc s ready


end IsaWitness.Std.Forms.Branch
