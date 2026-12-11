/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Model.Agree

@[expose] public section

-- CORE: The SIMD register is a slice of Z, and a vector write restores exactly that register.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg

theorem readV_run (i : Fin 32) (n : Nat) (hn : Width n) (s : State) :
    V_read i.val n s = .ok (readV i n s.regs) s := by
  have hi : (i.val : Int) ≤ 31 := by omega
  unfold Width at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [V_read, readV, ArmFull.assert, PreSail.assert, hi, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked, i.isLt]

theorem agree_Z {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (i : Fin 32) (hm : Loc.z i ∈ ls) :
    r._Z[i] = r'._Z[i] := by
  have hp := congrArg (fun rs : Regs => rs._Z[i]) (h _ hm)
  simpa [Loc.copy] using hp

theorem updateZ_frames (i : Fin 32) (value : BitVec 2048) : Footprint.Frames [(.z i : Loc)] (updateZ i value) := by
  intro r
  simp only [Footprint.restore, List.foldl, Loc.copy, updateZ]
  congr 1
  apply Vector.ext
  intro n hn
  by_cases he : n = i.val <;> simp [he]

def storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Regs → Int) : Prog :=
  .choose 514 .bool fun z =>
    .setRegs (fun s r => updateZ i (updatedZValue r._Z[i] (value s) (vlen r) z) r) [.z i]
      (fun s r => updateZ_frames i (updatedZValue r._Z[i] (value s) (vlen r) z) r) .done

def store (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Int) : Prog :=
  storeWith i value (fun _ => vlen)

theorem storeWith_run (i : Fin 32) {n : Nat} (value : Regs → BitVec n) (vlen : Regs → Int) (s : State) :
    (storeWith i (fun t => value t.regs) vlen).run s = (store i (fun _ => value s.regs) (vlen s.regs)).run s := by
  rfl

theorem vectorUpdate_eq (z : Vector (BitVec 2048) 32) (i : Fin 32) (v : BitVec 2048) :
    vectorUpdate z i.val v = z.set i v := by
  have h : i.val < z.toArray.size := by simpa using i.isLt
  simp [vectorUpdate, Vector.set!, Array.setIfInBounds, Array.set, h]

theorem store_run {n : Nat} (i : Fin 32) (hn : Width n) (value : BitVec n) (vl : Int)
    (s s' s'' : State) (enabled : Bool)
    (hvl : CurrentVL_read () s = .ok vl s')
    (hen : IsSVEEnabled s'.regs.PSTATE.EL s' = .ok enabled s'') :
    V_set i.val n value s = (store i (fun _ => value) (if enabled then vl else 128)).run s'' := by
  have hi : (i.val : Int) ≤ 31 := by omega
  unfold Width at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [V_set, hvl, hen, store, storeWith, updatedZValue, updateZ, ConstrainUnpredictableBool, hi,
      ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
      PreSail.writeReg_apply, occLabel_run, Prog.run_choose, Prog.run_setRegs, Undef.run,
      undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, bumpState, Sail.Int.toNatChecked, Int.toNatChecked, i.isLt, vectorUpdate_eq,
      Functions.MAX_VL, Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, sail_ite_apply]
  all_goals
    cases hz : oracleChoiceSource.chooseAt .bool (nextLabel 514 s'') s''.choiceState <;>
    simp (config := {failIfUnchanged := false}) [hz] <;> rfl

private theorem toNatChecked_nonneg (v : Int) (nonneg : 0 ≤ v) :
    Sail.Int.toNatChecked v = v.toNat := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left nonneg]

-- CORE: Both branches of the V_set choice write the same low 128 bits.
theorem updatedZValue_vlow {n : Nat} (old : BitVec 2048) (value : BitVec n)
    (vlen : Int) (covers : 128 ≤ vlen) (zeroUpper : Bool) :
    (updatedZValue old value vlen zeroUpper).extractLsb' 0 128 = value.zeroExtend 128 := by
  have hpos : 0 ≤ vlen := by omega
  have predecessor : 0 ≤ vlen - 1 := by omega
  have size : Sail.Int.toNatChecked (vlen - 1) - 0 + 1 = Sail.Int.toNatChecked vlen := by
    rw [toNatChecked_nonneg _ predecessor, toNatChecked_nonneg _ hpos]
    omega
  have coversChecked : 128 ≤ Sail.Int.toNatChecked vlen := by
    rw [toNatChecked_nonneg _ hpos]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have regIndex : i < 2048 := by omega
  have vlIndex : i < Sail.Int.toNatChecked vlen := by omega
  cases zeroUpper
  · simp only [updatedZValue, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb',
      Nat.zero_add, hi, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      BitVec.getLsbD_and, BitVec.shiftLeft_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    generalize h : Sail.Int.toNatChecked (vlen - 1) = last at *
    have exactSize : last - 0 + 1 = Sail.Int.toNatChecked vlen := size
    rw [← exactSize] at vlIndex
    have same : (Sail.BitVec.castWidth (m := last - 0 + 1)
      (value.setWidth (Sail.Int.toNatChecked vlen))).getLsbD i =
      (value.setWidth (Sail.Int.toNatChecked vlen)).getLsbD i := by
      generalize eq : Sail.Int.toNatChecked vlen = len at *
      clear h eq
      subst len
      rw [Sail.BitVec.castWidth_eq]
    have lastBound : i < last + 1 := by omega
    have lenBound : i < Sail.Int.toNatChecked vlen := by omega
    simp [regIndex, lastBound]
    rw [← BitVec.getLsbD_eq_getElem lastBound, same]
    simp [lenBound]
  · simp [updatedZValue, BitVec.zeroExtend, hi, regIndex]

theorem storeWith_vlow {n : Nat} (i : Fin 32) (value : Regs → BitVec n)
    (vlen : Regs → Int) (s : State) (covers : 128 ≤ vlen s.regs) :
    ∃ t, (storeWith i (fun u => value u.regs) vlen).run s = .ok () t ∧
      (∀ j : Fin 32, (t.regs._Z[j]).extractLsb' 0 128 =
        if i = j then (value s.regs).zeroExtend 128 else (s.regs._Z[j]).extractLsb' 0 128) := by
  let z := oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState
  let t := { bumpState 514 s with
    regs := updateZ i (updatedZValue s.regs._Z[i] (value s.regs) (vlen s.regs) z) s.regs }
  refine ⟨t, ?_, ?_⟩
  · simp [storeWith, t, z, Prog.run, Undef.run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure] <;> rfl
  · intro j
    by_cases h : i = j
    · subst j
      simp [t, updateZ, updatedZValue_vlow, covers]
    · have diff : i.val ≠ j.val := fun same => h (Fin.ext same)
      simp [t, updateZ, h, diff]

theorem readV_vlow {n : Nat} (i : Fin 32) (r : Regs) (legal : Width n) :
    readV i n r = ((r._Z[i]).extractLsb' 0 128).extractLsb' 0 n := by
  have bound : n ≤ 128 := by
    unfold Width at legal
    rcases legal with rfl | rfl | rfl | rfl | rfl <;> decide
  have pos : 0 < n := by
    unfold Width at legal
    rcases legal with rfl | rfl | rfl | rfl | rfl <;> decide
  have shape : n - 1 - 0 + 1 = n := by omega
  unfold readV Sail.BitVec.extractLsb BitVec.extractLsb
  generalize h : n - 1 - 0 + 1 = len
  have same := h.symm.trans shape
  clear h
  subst len
  rw [Sail.BitVec.castWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have window : i < 128 := by omega
  simp [hi, window]


end IsaWitness.Std.SimdReg
