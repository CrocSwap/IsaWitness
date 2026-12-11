/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.LogicalImm.Core
public import IsaWitness.Std.Forms.Bitfield.Core.Defs
import all IsaWitness.Std.Forms.Bitfield.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.MaskImmediate (Fields)
open IsaWitness.Std.Forms.LogicalImm (width widthCases operand)
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64 set_back set_after readsList readsList_bti)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Bitfield

private theorem low5_bound : ∀ i : Fin 64, (BitVec.ofFin i : BitVec 6).getLsbD 5 = false → i.val < 32 := by decide

theorem legal_imms (x : Fields) (h : wrongFields x = false) : x.imms.toNat < width x := by
  rcases bit1_cases x.sf with hs | hs
  · have zero : x.imms.getLsbD 5 = false := by
      simp [wrongFields, hs, Bool.or_eq_false_iff] at h
      exact h.2
    simpa [width, hs] using low5_bound x.imms.toFin zero
  · simpa [width, hs] using x.imms.isLt

private theorem sameCast {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the model bitfield result is a rotated, masked source merged with its specified fill.
theorem execute_eq {n : Nat} (extend inzero : Bool) (x : Fields)
    (widthLegal : n = 64 ∨ n = 32) (immsFits : x.imms.toNat < n)
    (wmask tmask : BitVec n) (s : State) :
    execute_aarch64_instrs_integer_bitfield x.Rd.toNat n extend inzero x.Rn.toNat
      x.immr.toNat x.imms.toNat tmask wmask s = .ok () { s with regs := writeResult extend inzero x wmask tmask s.regs } := by
  have cmp : (x.imms.toNat <b n) = true := decide_eq_true immsFits
  rcases widthLegal with rfl | rfl
  all_goals
    delta execute_aarch64_instrs_integer_bitfield
    cases extend <;> cases inzero <;> by_cases hd : x.Rd.toNat = 31 <;>
      simp (config := {decide := true}) only [bind, EStateM.bind, EStateM.map, Functor.map, pure, EStateM.pure,
        sameCast, Bool.false_eq_true, Bool.true_and, Bool.and_true, cmp, hd, ArmFull.assert, PreSail.assert,
        ↓reduceIte, ↓reduceDIte, x_read64_total_spec _ _ x.Rd.isLt, x_read64_total_spec _ _ x.Rn.isLt,
        x_read32_total_spec _ _ x.Rd.isLt, x_read32_total_spec _ _ x.Rn.isLt,
        x_write64_total_spec _ _ _ x.Rd.isLt, x_write32_total_spec _ _ _ x.Rd.isLt,
        writeResult, result, operand, writeX64, rd64, rd32, Zeros] <;> rfl

theorem resultFrames {n : Nat} (extend inzero : Bool) (x : Fields) (wmask tmask : BitVec n) :
    (footprint x).Frames (writeResult extend inzero x wmask tmask) := by
  intro r
  unfold footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    simp [h, hne, Loc.copy, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    simp [he, Loc.copy]

theorem resultAgree {n : Nat} (extend inzero : Bool) (x : Fields) (wmask tmask : BitVec n)
    {r r' : Regs} (h : Agree readsList r r') :
    Agree (footprint x) (writeResult extend inzero x wmask tmask r)
      (writeResult extend inzero x wmask tmask r') := by
  intro l hl
  unfold footprint at hl
  split at hl
  · rename_i hrange
    have hne : x.Rd.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst hl
    have same (i : BitVec 5) : operand n i r = operand n i r' := by
      simp [operand, rd64_agree _ h, rd32_agree _ h]
    simp [writeResult, writeX64, hne, Loc.copy, same, set_after]
  · simp at hl

def execProg (extend inzero : Bool) (x : Fields) : Prog :=
  if wrongFields x then .raise (fun _ => .Error_Undefined ())
  else match masks x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some (wmask, tmask) =>
      .setRegs (fun _ => writeResult extend inzero x wmask tmask) (footprint x)
        (fun _ => resultFrames extend inzero x wmask tmask) .done

def execSpec (extend inzero : Bool) : BtiStep.ExecSpec Fields where
  prog := execProg extend inzero
  reads := readsList
  prog_reads := by
    intro x
    unfold execProg
    split
    · exact .raise (fun _ _ _ => rfl)
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact .setRegs (fun _ _ _ _ _ h => resultAgree extend inzero x _ _ h) .done
  bti_reads := readsList_bti

theorem exec_eq (extend inzero : Bool) : BtiStep.ExecEq (execBody extend inzero) (execSpec extend inzero) := by
  intro x s _
  change execBody extend inzero x s = (execProg extend inzero x).run s
  cases bad : wrongFields x
  · cases hm : masks x with
    | none => simp only [execBody, execProg, bad, Bool.false_eq_true, ↓reduceIte, hm, Prog.run_raise]; rfl
    | some pair =>
      obtain ⟨wmask, tmask⟩ := pair
      simp only [execBody, execProg, bad, Bool.false_eq_true, ↓reduceIte, hm, Prog.run_setRegs, Prog.run_done,
        execute_eq extend inzero x (widthCases x) (legal_imms x bad)] <;> rfl
  · simp only [execBody, execProg, bad, ↓reduceIte, Prog.run_raise]; rfl

end IsaWitness.Std.Forms.Bitfield
