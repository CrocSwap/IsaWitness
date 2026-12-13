/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsUpd
import IsaWitness.ModelIface.Arch.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# P8: translating again after the flag update (math-1)
-/

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000

/-! ## Bytes -/

theorem byte_testBit (x s j : Nat) :
    (((x >>> s) % 256) <<< s).testBit j = (decide (s ≤ j) && decide (j < s + 8) && x.testBit j) :=
        by
  rw [show (256 : Nat) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ j
  · rw [show s + (j - s) = j by omega]
    by_cases h2 : j < s + 8
    · simp [h1, h2, show j - s < 8 by omega]
    · simp [h1, h2, show ¬ j - s < 8 by omega]
  · simp [show ¬ j ≥ s by omega, h1]

theorem writeDesc_byte (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (writeDesc m ee A v (A + i)).toNat = (v.toNat >>> (8 * (if ee then 7 - i else i))) % 256 := by
  unfold writeDesc
  rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩, BitVec.toNat_ofNat, Nat.add_sub_cancel_left]

/-- Reading back the written descriptor gives it. -/
theorem readDesc_writeDesc (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) :
    readDesc (writeDesc m ee A v) ee A = v := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [writeDesc_byte m ee A v 0 (by omega), writeDesc_byte m ee A v 1 (by omega),
    writeDesc_byte m ee A v 2 (by omega), writeDesc_byte m ee A v 3 (by omega),
    writeDesc_byte m ee A v 4 (by omega), writeDesc_byte m ee A v 5 (by omega),
    writeDesc_byte m ee A v 6 (by omega), writeDesc_byte m ee A v 7 (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro j
  have hlt : ¬ j < 64 → v.toNat.testBit j = false := fun h =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  cases ee <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_or,
        byte_testBit,
      Nat.zero_testBit, Bool.false_or] <;>
    (cases hb : v.toNat.testBit j <;> by_cases hj : j < 64 <;> simp_all <;> omega)

/-- Outside the written bytes memory is unchanged, so an aligned descriptor elsewhere reads the
  same. -/
theorem readDesc_writeDesc_other (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) (x : Nat)
    (hA : A % 8 = 0) (hx : x % 8 = 0) (hne : x ≠ A) :
    readDesc (writeDesc m ee A v) ee x = readDesc m ee x := by
  apply readDesc_congr
  intro i hi
  unfold writeDesc
  rw [if_neg (by omega)]

/-! ## Alignment of descriptor reads -/

theorem shl_mod8 (y k : Nat) (hk : 3 ≤ k) : (y <<< k) % 8 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.shiftLeft_eq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_left _ _)

theorem or_mod8 (a b : Nat) (ha : a % 8 = 0) (hb : b % 8 = 0) : (a ||| b) % 8 = 0 := by
  have ha' : a % 2 ^ 3 = 0 % 2 ^ 3 := ha
  have hb' : b % 2 ^ 3 = 0 % 2 ^ 3 := hb
  show (a ||| b) % 2 ^ 3 = 0
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.zero_testBit]
  by_cases hj : j < 3
  · rw [testBit_congr_low ha' j hj, testBit_congr_low hb' j hj]; simp
  · simp [hj]

theorem descAddr_aligned (c : Cfg) (level base : Nat) (va : BitVec 64) (h : base % 8 = 0) :
    c.descAddr level base va % 8 = 0 := by
  unfold Cfg.descAddr
  exact or_mod8 _ _ h (shl_mod8 _ _ (Nat.le_refl 3))

theorem nextTable_aligned (c : Cfg) (d : Nat) : c.nextTable d % 8 = 0 := by
  have := granuleBits_ge c.tgx
  unfold Cfg.nextTable
  dsimp only
  split
  · exact or_mod8 _ _ (shl_mod8 _ _ (by omega)) (shl_mod8 _ _ (by omega))
  · exact shl_mod8 _ _ (by omega)

theorem tableBase0_aligned (c : Cfg) : c.tableBase0 % 8 = 0 := by
  unfold Cfg.tableBase0
  dsimp only
  split
  · exact shl_mod8 _ _ (by omega)
  · exact shl_mod8 _ _ (by omega)

/-! ## Bits a walk reads -/

theorem field_congr_bits {v v' hi lo : Nat} (h : ∀ k, lo ≤ k → k ≤ hi → v'.testBit k = v.testBit k)
    :
    field v' hi lo = field v hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < hi + 1 - lo
  · simp only [hj, decide_true, Bool.true_and]; exact h _ (by omega) (by omega)
  · simp [hj]

theorem FlagsOnly.field {d d' : BitVec 64} (h : FlagsOnly d d') (hi lo : Nat)
    (hk : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    _root_.IsaWitness.Std.Translate.field d'.toNat hi lo = _root_.IsaWitness.Std.Translate.field
        d.toNat hi lo :=
  field_congr_bits fun k h1 h2 => h k (hk k h1 h2).1 (hk k h1 h2).2

theorem FlagsOnly.nextTable {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') :
    c.nextTable d'.toNat = c.nextTable d.toNat := by
  have := granuleBits_ge c.tgx
  unfold Cfg.nextTable
  dsimp only
  rw [h.field 47 (granuleBits c.tgx) (fun k _ _ => by omega), h.field 15 12 (fun k _ _ => by omega)]

theorem FlagsOnly.leafBase {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') (level : Nat) :
    c.leafBase level d'.toNat = c.leafBase level d.toNat := by
  have := granuleBits_ge c.tgx
  unfold Cfg.leafBase
  dsimp only
  rw [h.field 47 _ (fun k _ _ => by omega), h.field 15 12 (fun k _ _ => by omega)]

theorem FlagsOnly.contiguous {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') (level : Nat) :
    c.contiguous level d'.toNat = c.contiguous level d.toNat := by
  unfold Cfg.contiguous
  rw [h 52 (by omega) (by omega)]

theorem FlagsOnly.outputAddr {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') (level : Nat) (va :
    BitVec 64) :
    c.outputAddr level (c.leafBase level d'.toNat) d'.toNat va =
      c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
  unfold Cfg.outputAddr
  rw [h.leafBase level, h.contiguous level]

theorem FlagsOnly.add {d d' : BitVec 64} (h : FlagsOnly d d') (t : TablePerms) :
    t.add d'.toNat = t.add d.toNat := by
  unfold TablePerms.add
  rw [h.field 62 61 (fun k _ _ => by omega), h 60 (by omega) (by omega), h 59 (by omega) (by omega)]


/-! ## The walk after a flag-only change of one descriptor -/

theorem walkFrom_leaf_aligned (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (l a : Nat) (d : BitVec 64) (t' : TablePerms), base %
        8 = 0 →
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, d, t') → a % 8 = 0
  | 0, level, base, t, l, a, d, t', _, h => by simp only [Cfg.walkFrom, reduceCtorEq] at h
  | fuel + 1, level, base, t, l, a, d, t', hb, h => by
    simp only [Cfg.walkFrom] at h
    split at h
    · simp only [reduceCtorEq] at h
    · revert h
      generalize readDesc m c.ee (c.descAddr level base va) = d0
      intro h
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte, reduceCtorEq] at h
      · by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true] at h
          exact walkFrom_leaf_aligned c m va fuel _ _ _ l a d t' (nextTable_aligned c _) h
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true] at h
          split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                  (try split at h) <;>
            simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
            (obtain ⟨-, rfl, -, -⟩ := h; exact descAddr_aligned c level base va hb)

theorem walkFrom_stable (c : Cfg) (m m' : PhysMem) (va : BitVec 64) (A : Nat) (D' : BitVec 64)
    (hR : FlagsOnly (readDesc m c.ee A) D')
    (hAF : (readDesc m c.ee A).toNat.testBit 10 = true → D'.toNat.testBit 10 = true)
    (hm' : ∀ x, x % 8 = 0 → readDesc m' c.ee x = if x = A then D' else readDesc m c.ee x) :
    ∀ (fuel level base : Nat) (t : TablePerms) (r : List Nat) (l a : Nat) (d : BitVec 64) (t' :
        TablePerms),
      base % 8 = 0 → c.walkFrom m va fuel level base t = (r, .ok (l, a, d, t')) →
      c.walkFrom m' va fuel level base t = (r, .ok (l, a, (if a = A then D' else d), t'))
  | 0, level, base, t, r, l, a, d, t', _, h => by
    simp only [Cfg.walkFrom, Prod.mk.injEq, reduceCtorEq, and_false] at h
  | fuel + 1, level, base, t, r, l, a, d, t', hb, h => by
    simp only [Cfg.walkFrom] at h ⊢
    have hx := descAddr_aligned c level base va hb
    rw [hm' _ hx]
    split at h
    · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
    · rename_i hoa
      simp only [hoa, Bool.false_eq_true, ↓reduceIte]
      have hR0 : FlagsOnly (readDesc m c.ee (c.descAddr level base va))
          (if c.descAddr level base va = A then D' else readDesc m c.ee (c.descAddr level base va))
              := by
        by_cases e : c.descAddr level base va = A
        · rw [if_pos e, e]; exact hR
        · rw [if_neg e]; intro k _ _; rfl
      have hAF0 : (readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10 = true →
          (if c.descAddr level base va = A then D' else
              readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10
            = true := by
        by_cases e : c.descAddr level base va = A
        · rw [if_pos e, e]; exact hAF
        · rw [if_neg e]; exact id
      revert h hR0 hAF0
      generalize hd1 : (if c.descAddr level base va = A then D' else
          readDesc m c.ee (c.descAddr level base va)) = d1
      generalize readDesc m c.ee (c.descAddr level base va) = d0 at hd1
      intro h hR0 hAF0
      simp only [hR0 0 (by omega) (by omega), hR0 1 (by omega) (by omega), hR0 16 (by omega) (by
          omega),
        hR0.nextTable, hR0.add, hR0.contiguous, hR0.outputAddr]
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, and_false] at h
      · simp only [e1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e2, ↓reduceIte] at h ⊢
          generalize hW : c.walkFrom m va fuel (level + 1) _ _ = W at h
          obtain ⟨r1, w1⟩ := W
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [walkFrom_stable c m m' va A D' hR hAF hm' fuel _ _ _ r1 l a d t' (nextTable_aligned c
              _) hW]
        · simp only [e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i he3
            simp only [he3, ↓reduceIte]
            split at h
            · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
            · rename_i hc1; simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              split at h
              · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
              · rename_i hc2; simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                split at h
                · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
                · rename_i hc3; simp only [hc3, Bool.false_eq_true, ↓reduceIte]
                  split at h
                  · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
                  · rename_i hc4
                    have hc4' : ¬(!d1.toNat.testBit 10 && !c.ha) = true := by
                      intro hh
                      apply hc4
                      cases hha : c.ha
                      · cases h10 : d0.toNat.testBit 10
                        · rfl
                        · have := hAF0 h10; simp [this] at hh
                      · simp [hha] at hh
                    simp only [hc4', Bool.false_eq_true, ↓reduceIte]
                    simp only [Prod.mk.injEq, Except.ok.injEq] at h
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                    rw [hd1]
          · rename_i hc0; simp only [hc0, Bool.false_eq_true, ↓reduceIte]
            simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h


/-! ## The updated descriptor -/

theorem leafUpdate_eq (a : Nat) (d : BitVec 64) (af db : Bool) :
    leafUpdate a d af db =
      if (updVal d af db != d) = true then some { addr := a, old := d, new := updVal d af db } else
          none := rfl

theorem one_shl_getLsbD (n k : Nat) (hn : n < 64) : (1#64 <<< n).getLsbD k = decide (k = n) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : k = n
  · subst h; simp [hn]
  · have : ¬(k - n = 0 ∧ ¬ k < n) := by omega
    simp only [h, decide_false]
    cases h1 : decide (k < 64) <;> cases h2 : decide (k < n) <;> cases h3 : decide (k - n = 0) <;>
      simp_all <;> omega

theorem updVal_getLsbD (d : BitVec 64) (af db : Bool) (k : Nat) :
    (updVal d af db).getLsbD k = ((decide (k = 10) && af) || (d.getLsbD k &&
        !(decide (k = 7) && db))) := by
  unfold updVal
  by_cases hk : k < 64
  · cases af <;> cases db <;>
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
          BitVec.getLsbD_not,
        one_shl_getLsbD 10 k (by omega), one_shl_getLsbD 7 k (by omega), decide_eq_true hk] <;>
      by_cases h10 : k = 10 <;> by_cases h7 : k = 7 <;> simp [h10, h7] <;> omega
  · have e1 : (updVal d af db).getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
    unfold updVal at e1
    rw [e1, BitVec.getLsbD_of_ge d k (by omega)]
    simp [show k ≠ 10 by omega]

theorem testBit_toNat_eq (x : BitVec 64) (k : Nat) : x.toNat.testBit k = x.getLsbD k := rfl

theorem updVal_flagsOnly (d : BitVec 64) (af db : Bool) : FlagsOnly d (updVal d af db) := by
  intro k h7 h10
  rw [testBit_toNat_eq, testBit_toNat_eq, updVal_getLsbD]
  simp [h7, h10]

theorem updVal_af (d : BitVec 64) (af db : Bool) :
    d.toNat.testBit 10 = true → (updVal d af db).toNat.testBit 10 = true := by
  rw [testBit_toNat_eq, testBit_toNat_eq, updVal_getLsbD]; intro h; simp [h]

theorem updVal_idem (d : BitVec 64) (af db : Bool) : updVal (updVal d af db) af db = updVal d af db
    := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  rw [updVal_getLsbD, updVal_getLsbD]
  cases af <;> cases db <;> by_cases h10 : k = 10 <;> by_cases h7 : k = 7 <;> simp [h10, h7] <;>
      omega

theorem updVal_bit7 (d : BitVec 64) (af : Bool) : (updVal d af false).toNat.testBit 7 =
    d.toNat.testBit 7 := by
  rw [testBit_toNat_eq, testBit_toNat_eq, updVal_getLsbD]; simp

/-! ## Attributes and permissions see no flag change -/

theorem FlagsOnly.attrs {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') (acc : Access) :
    c.attrs acc d'.toNat = c.attrs acc d.toNat := by
  unfold Cfg.attrs
  rw [h.field 4 2 (fun k _ _ => by omega), h.field 9 8 (fun k _ _ => by omega)]

theorem field76_and1 (x : Nat) : field x 7 6 &&& 1 = field x 6 6 := by
  rw [Nat.and_one_is_mod]
  unfold field
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem FlagsOnly.el0Perms {c : Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (h7 : c.dbmWritable d.toNat = true ∨ d'.toNat.testBit 7 = d.toNat.testBit 7) (t : TablePerms) :
    c.el0Perms t d'.toNat = c.el0Perms t d.toNat := by
  have hdbm : c.dbmWritable d'.toNat = c.dbmWritable d.toNat := by
    unfold Cfg.dbmWritable; rw [h 51 (by omega) (by omega)]
  unfold Cfg.el0Perms
  rw [hdbm, h 54 (by omega) (by omega)]
  rcases h7 with h7 | h7
  · rw [h7, if_pos rfl, if_pos rfl, field76_and1, field76_and1, h.field 6 6 (fun k _ _ => by omega)]
  · have : _root_.IsaWitness.Std.Translate.field d'.toNat 7 6 =
        _root_.IsaWitness.Std.Translate.field d.toNat 7 6 := field_congr_bits fun k h1 h2 => by
      by_cases e : k = 7
      · subst e; exact h7
      · exact h k e (by omega)
    rw [this]

/-! ## P8 -/

/-- **P8** -/
theorem updateIdempotent : UpdateIdempotent := by
  intro c m acc va alt u pa a' nG gp hmem hout hupd
  show _ ∈ (translate c (writeDesc m c.ee u.addr u.new) acc va).alts
  obtain ⟨r, level, a, d, t, hc, hw, rfl⟩ := ok_alt_src hmem hout
  obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m acc va hc hw
  rw [← hdbw] at hmem hout hupd
  -- the update
  simp only [okAltOf, leafUpdate_eq] at hupd
  split at hupd
  · rename_i hne
    simp only [Option.some.injEq] at hupd
    subst hupd
    simp only
    -- which branch the successful alternative came from
    have key : al = false ∧ (idv = true ∨ pf = false) := by
      rw [he] at hmem
      simp only at hmem
      cases al
      · cases idv
        · cases pf
          · exact ⟨rfl, .inr rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
            have := fAlts_outcome hmem; simp [okAltOf] at this
        · exact ⟨rfl, .inl rfl⟩
      · simp only [↓reduceIte] at hmem
        have := fAlts_outcome hmem; simp [okAltOf] at this
    -- the walk on the updated memory
    have hrd := walkFrom_leaf_read c m va 4 _ _ _ level a d t (by rw [hw])
    rw [hw] at hrd
    have ha8 := walkFrom_leaf_aligned c m va 4 _ _ _ level a d t (tableBase0_aligned c) (by rw [hw])
    have hm' : ∀ x, x % 8 = 0 → readDesc (writeDesc m c.ee a (updVal d c.ha dbw)) c.ee x =
        if x = a then updVal d c.ha dbw else readDesc m c.ee x := by
      intro x hx
      by_cases e : x = a
      · rw [if_pos e, e, readDesc_writeDesc]
      · rw [if_neg e, readDesc_writeDesc_other m c.ee a _ x ha8 hx e]
    have hw' := walkFrom_stable c m (writeDesc m c.ee a (updVal d c.ha dbw)) va a (updVal d c.ha
        dbw)
      (by rw [← hrd.2]; exact updVal_flagsOnly d c.ha dbw) (by
          rw [← hrd.2]; exact updVal_af d c.ha dbw)
      hm' 4 _ _ _ r level a d t (tableBase0_aligned c) hw
    rw [if_pos rfl] at hw'
    have hfl := updVal_flagsOnly d c.ha dbw
    have h7 : c.dbmWritable d.toNat = true ∨
        (updVal d c.ha dbw).toNat.testBit 7 = d.toNat.testBit 7 := by
      cases hdb : dbw
      · exact .inr (updVal_bit7 d c.ha)
      · left; rw [hdbw] at hdb; simp only [Bool.and_eq_true] at hdb; exact hdb.1
    have hat := hfl.attrs (c := c) acc
    have hp := hfl.el0Perms h7 t
    have hdbm : c.dbmWritable (updVal d c.ha dbw).toNat = c.dbmWritable d.toNat := by
      unfold Cfg.dbmWritable; rw [hfl 51 (by omega) (by omega)]
    obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ :=
      translate_ok_shape c (writeDesc m c.ee a (updVal d c.ha dbw)) acc va hc hw'
    simp only [hat, hp] at hal' hpf' hidv'
    rw [hdbm, ← hdbw] at hdbw'
    obtain rfl : al' = al := hal'.trans hal.symm
    obtain rfl : pf' = pf := hpf'.trans hpf.symm
    obtain rfl : idv' = idv := hidv'.trans hidv.symm
    subst hdbw'
    rw [he']
    have htarget : ({ outcome := .ok pa a' nG gp, update := none } : Alt) =
        okAltOf c acc va level a (updVal d c.ha dbw') dbw' := by
      simp only [okAltOf, Outcome.ok.injEq] at hout
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hout
      simp only [okAltOf, hfl.outputAddr, hat, hfl 11 (by omega) (by omega), hfl 50 (by omega) (by
          omega),
        leafUpdate_eq, updVal_idem, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [htarget]
    obtain ⟨hal0, hk⟩ := key
    subst hal0
    rcases hk with hk | hk
    · subst hk; simp
    · subst hk; cases idv' <;> simp
  · cases hupd

end IsaWitness.Std.Translate
