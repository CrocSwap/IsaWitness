/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Extract.Core.Defs
import all IsaWitness.Std.Forms.Extract.Core.Defs
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Extract

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the inclusive Sail slice has exactly the operand width, with no wrap in its index.
theorem takeSlice {lsb width n : Nat} (w : BitVec n) (hw : 0 < width) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb w (lsb + width - 1) lsb) : BitVec width) =
      w.extractLsb' lsb width := by
  have he : lsb + width - 1 - lsb + 1 = width := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have castBits {a b : Nat} (eq : a = b) (v : BitVec a) :
      (eq ▸ v : BitVec b).getLsbD i = v.getLsbD i := by cases eq; rfl
  rw [Sail.BitVec.castWidth, dite_eq_left he, castBits]
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', he, hi, decide_true, Bool.true_and]

private theorem nonnegativeUpper (lsb width : Nat) (hw : 0 < width) :
    Sail.Int.toNatChecked ((lsb : Int) + (width : Int) - 1) = lsb + width - 1 := by
  have h : 0 ≤ (lsb : Int) + (width : Int) - 1 := by omega
  rw [Sail.Int.toNatChecked, ite_eq_left h]
  rw [show ((lsb : Int) + (width : Int) - 1) = ((lsb + width - 1 : Nat) : Int) by omega]
  exact Int.toNat_natCast _

theorem takeCheckedSlice {lsb width n : Nat} (w : BitVec n) (hw : 0 < width) :
    (Sail.BitVec.castWidth
      (Sail.BitVec.extractLsb w (Sail.Int.toNatChecked ((lsb : Int) + (width : Int) - 1)) lsb) :
      BitVec width) = w.extractLsb' lsb width := by
  have h := congrArg (fun hi => (Sail.BitVec.castWidth (Sail.BitVec.extractLsb w hi lsb) : BitVec width))
    (nonnegativeUpper lsb width hw)
  exact h.trans (takeSlice w hw)

-- CORE: the 32-bit guard implies the architectural shift range; for 64 bits the field width suffices.
theorem lsb_lt (x : Operands) (ok : bad x = false) : x.lsb.toNat < if wide x then 64 else 32 := by
  rcases AddSubImm.bit1_cases x.sf with hs | hs
  · have hb : x.lsb.getLsbD 5 = false := by
      simp only [bad, hs, BitVec.reduceBEq, Bool.true_and, Bool.or_eq_false_iff] at ok
      exact ok.2
    have hz : x.lsb.toNat.testBit 5 = false := hb
    have hdiv : x.lsb.toNat / 32 % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hz
      have hn : x.lsb.toNat / 32 % 2 ≠ 1 := of_decide_eq_false hz
      omega
    simp only [wide, hs, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have := x.lsb.isLt
    omega
  · simpa [wide, hs] using x.lsb.isLt

theorem body_run (x : Operands) (s : State) : body x s = (execProg x).run s := by
  by_cases hb : bad x = true
  · simp [body, execProg, hb, Prog.run_raise]
    rfl
  · have hbad : bad x = false := Bool.eq_false_iff.mpr hb
    have hlsb := lsb_lt x hbad
    unfold body execProg
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, GprResult.run, BtiStep.bumpsState, List.foldl]
    cases hw : wide x <;>
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at hlsb ⊢
    all_goals
      have bound (w : Nat) (h : x.lsb.toNat < w) :
          (((x.lsb.toNat : Int) + (w : Int) - 1) <b (2 * (w : Int))) = true :=
        decide_eq_true (by omega)
      have ha := bound _ hlsb
      simp only [execute_aarch64_instrs_integer_ins_ext_extract_immediate, bind, EStateM.bind,
        Functor.map, EStateM.map, castSame, x_read64_total_spec _ _ x.Rn.isLt,
        x_read64_total_spec _ _ x.Rm.isLt, x_read32_total_spec _ _ x.Rn.isLt, x_read32_total_spec _ _ x.Rm.isLt,
        ha, ArmFull.assert, PreSail.assert, pure, EStateM.pure, takeSlice _ (by decide : 0 < 64), takeSlice _ (by decide : 0 < 32),
        x_write64_total_spec _ _ _ x.Rd.isLt, x_write32_total_spec _ _ _ x.Rd.isLt, result, hw, rd64, rd32,
        Bool.false_eq_true, ↓reduceIte, writeX64]
      by_cases hd : x.Rd.toNat = 31 <;> simp only [hd, ↓reduceIte]
      all_goals first | rfl | (erw [takeCheckedSlice (lsb := x.lsb.toNat) _ (by decide : 0 < 32)] <;> rfl) |
        (erw [takeCheckedSlice (lsb := x.lsb.toNat) _ (by decide : 0 < 64)] <;> rfl)

theorem exec_eq {F : Type} (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body (operands x)) (execSpec operands) := fun x s _ => body_run (operands x) s

end IsaWitness.Std.Forms.Extract
