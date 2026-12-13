/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubExtend.Extend.Defs
import IsaWitness.ModelIface.Core.P.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend

theorem decodeKind_run (bits : BitVec 3) (s : State) :
    DecodeRegExtend bits s = .ok (kind bits) s := by
  rcases bits with ⟨n, hn⟩
  change n < 8 at hn
  iterate 8 (rcases n with _ | n; · rfl)
  omega

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: shift at most four keeps the intermediate slice nonempty and no wider than the register.
theorem hi_nonnegative (w : Nat) (ext : ExtendType) (amount : Nat) (hw : 8 ≤ w) (ha : amount ≤ 4) :
    0 ≤ hiIndex w ext amount := by
  have hpos : 8 ≤ widthOf ext := by cases ext <;> decide
  simp only [hiIndex, Int.min_def]
  split <;> omega

theorem seed_width (w : Nat) (ext : ExtendType) (amount : Nat) (hw : 8 ≤ w) (ha : amount ≤ 4) :
    (Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) +
      Sail.Int.toNatChecked (amount : Int) ≤ w := by
  have h := hi_nonnegative w ext amount hw ha
  rw [Sail.Int.toNatChecked, ite_eq_left h]
  have ham : Sail.Int.toNatChecked (amount : Int) = amount := by
    rw [Sail.Int.toNatChecked, ite_eq_left (Int.natCast_nonneg amount), Int.toNat_natCast]
  rw [ham]
  have upper : hiIndex w ext amount ≤ (w : Int) - amount - 1 := by
    simp only [hiIndex, Int.min_def]
    split <;> omega
  omega

private theorem extend_run {w n : Nat} (v : BitVec n) (u : Bool) (s : State)
    (hne : 0 < n) (hle : n ≤ w) :
    Extend v w u s = .ok (if u then Sail.BitVec.zeroExtend v w else sign_extend v w) s := by
  have hn0 : (n ≥b 0) = true := decide_eq_true (by omega)
  have hn1 : (n >b 0) = true := decide_eq_true (by omega)
  have hn2 : (w ≥b n) = true := decide_eq_true (by omega)
  cases u <;> simp only [Extend, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Sail.BitVec.length,
    hn0, hn1, hn2, ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, castSame]

-- CORE: the two draws are overwritten before selecting the signed or unsigned extension.
theorem extendReg_run (w : Nat) (ext : ExtendType) (amount : Nat) (rm : BitVec 5) (v : BitVec w) (s
    : State)
    (hw : 8 ≤ w) (ha : amount ≤ 4) (read : X_read rm.toNat w s = .ok v s) :
    ExtendReg rm.toNat ext amount w s = .ok (regValue ext amount v) (BtiStep.bumpsState extendSites
        s) := by
  have lo : ((amount : Int) ≥b 0) = true := decide_eq_true (by omega)
  have hi : ((amount : Int) ≤b 4) = true := decide_eq_true (by omega)
  have hlen := hi_nonnegative w ext amount hw ha
  have hseed := seed_width w ext amount hw ha
  have hne : 0 < (Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) +
      Sail.Int.toNatChecked (amount : Int) := by omega
  have bound : (0 ≤b hiIndex w ext amount) = true := decide_eq_true hlen
  have model := extend_run (seed ext amount v) (unsigned ext)
    (BtiStep.bumpsState extendSites s) hne hseed
  cases ext <;>
    simp only [ExtendReg, lo, hi, Bool.true_and, Bool.or_false, Bool.not_true,
      ArmFull.assert, PreSail.assert, bind, EStateM.bind, Functor.map, EStateM.map, castSame, read,
      PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          PreSail.undefined_bool_at,
      PreSail.undefined_int_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get,
          EStateM.get,
      unsigned, widthOf, hiIndex, seed, extendSites, BtiStep.bumpsState, List.foldl, bumpState]
          at bound model ⊢ <;>
    simp only [ite_true, EStateM.pure] <;>
    erw [read] <;>
    erw [bound] <;>
    simp only [ite_true, ↓reduceIte, EStateM.pure, regValue, unsigned, Bool.false_eq_true] <;>
    erw [model] <;> rfl

end IsaWitness.Std.Forms.AddSubExtend
