/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsAddr
import IsaWitness.ModelIface.Arch.Translate.Defs.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Address properties of the translation spec (math-1): P9, P10, P11

The d2.3 / d2.4 refutations of P10 / P11 over arbitrary `Cfg` (which led to `Cfg.WF`) are in
`props-addr-seal-20261204`.
-/

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- An allowed successful result is the leaf's `okAltOf`. -/
theorem ok_alt_src {c : Cfg} {m : PhysMem} {acc : Access} {va : BitVec 64} {alt : Alt} {pa : Nat}
    {a' : Attrs}
    {nG gp : Bool} (hmem : alt ∈ (translate c m acc va).alts) (hout : alt.outcome = .ok pa a' nG gp)
        :
    ∃ r level a d t, ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true ∧
      c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d, t)) ∧
      alt = okAltOf c acc va level a d (c.dbmWritable d.toNat && acc.write) := by
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc, List.mem_singleton] at hmem; subst hmem; cases hout
  · rw [translate_walkErr c m acc va hc hw, List.mem_singleton] at hmem; subst hmem; cases hout
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, -, hdbw, he⟩ := translate_ok_shape c m acc va hc hw
    refine ⟨r, level, a, d, t, hc, hw, ?_⟩
    rw [← hdbw]
    rw [he] at hmem
    simp only at hmem
    split at hmem
    · rw [fAlts_outcome hmem] at hout; cases hout
    · split at hmem
      · rcases List.mem_append.1 hmem with h | h
        · rw [fAlts_outcome h] at hout; cases hout
        · exact List.mem_singleton.1 h
      · split at hmem
        · rw [fAlts_outcome hmem] at hout; cases hout
        · exact List.mem_singleton.1 hmem

/-- Keeping the low `msb` bits of `v` keeps its low `g ≤ msb` bits. -/
theorem or_low_mod {g msb : Nat} (b v : Nat) (h : g ≤ msb) :
    (((b >>> msb) <<< msb) ||| (v % 2 ^ msb)) % 2 ^ g = v % 2 ^ g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < g
  · have : i < msb := by omega
    have : ¬ msb ≤ i := by omega
    simp [hi, *]
  · simp [hi]

/-- **P9** -/
theorem offsetKept : OffsetKept := by
  intro c m acc va alt pa a' nG gp hmem hout
  obtain ⟨r, level, a, d, t, -, -, rfl⟩ := ok_alt_src hmem hout
  simp only [okAltOf, Outcome.ok.injEq] at hout
  rw [← hout.1]
  unfold Cfg.outputAddr
  exact or_low_mod _ _ (by omega)


/-! ## VA congruence of the walk -/

/-- The walk depends on the VA only through the descriptor addresses at levels `startLevel..3` and
the output
range checks of leaves (levels with a block allowed, or level 3). -/
theorem walkFrom_va_congr (c : Cfg) (m : PhysMem) (va va' : BitVec 64)
    (hd : ∀ level base, c.startLevel ≤ level → level ≤ 3 → c.descAddr level base va' = c.descAddr
        level base va)
    (ho : ∀ level b d, (c.blockOK level = true ∨ level = 3) →
      c.oaOutOfRange (c.outputAddr level b d va') = c.oaOutOfRange (c.outputAddr level b d va)) :
    ∀ (fuel level base : Nat) (t : TablePerms), c.startLevel ≤ level → level ≤ 3 →
      c.walkFrom m va' fuel level base t = c.walkFrom m va fuel level base t
  | 0, level, base, t, _, _ => by simp only [Cfg.walkFrom]
  | fuel + 1, level, base, t, h1, h3 => by
    simp only [Cfg.walkFrom]
    rw [hd level base h1 h3]
    split
    · rfl
    · generalize readDesc m c.ee (c.descAddr level base va) = d
      by_cases e1 : (!d.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte]
      · by_cases e2 : (d.toNat.testBit 1 && level != 3) = true
        · have hl3 : level ≠ 3 := by intro e; subst e; simp at e2
          simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
          rw [walkFrom_va_congr c m va va' hd ho fuel (level + 1) _ _ (by omega) (by omega)]
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
          by_cases e3 : (d.toNat.testBit 1 || c.blockOK level) = true
          · have hl : c.blockOK level = true ∨ level = 3 := by
              cases hb : c.blockOK level
              · cases h1' : d.toNat.testBit 1
                · simp [hb, h1'] at e3
                · right; simp only [h1', Bool.true_and, bne_iff_ne, ne_eq, decide_not,
                    Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at e2
                  simpa using e2
              · exact .inl rfl
            simp only [e3, ↓reduceIte, ho level _ _ hl]
          · simp only [e3, ↓reduceIte, Bool.false_eq_true]

/-- `translate` depends on the VA only through the early range check, the walk, and the output
address of a leaf
the walk reaches. -/
theorem translate_va_congr (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64)
    (he : c.vaOutOfRange acc va' = c.vaOutOfRange acc va)
    (hw : c.walkFrom m va' 4 c.startLevel c.tableBase0 {} = c.walkFrom m va 4 c.startLevel
        c.tableBase0 {})
    (hpa : ∀ r level a d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d,
        t)) →
      c.outputAddr level (c.leafBase level d.toNat) d.toNat va' =
        c.outputAddr level (c.leafBase level d.toNat) d.toNat va) :
    translate c m acc va' = translate c m acc va := by
  unfold translate
  rw [he, hw]
  split
  · rfl
  · rcases h : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨r, w⟩
    cases w with
    | error e => rfl
    | ok v =>
      obtain ⟨level, a, d, t⟩ := v
      simp only [hpa r level a d t h]


/-! ## Bounds and bit agreement -/

theorem granuleBits_le (g : TGx) : granuleBits g ≤ 16 := by cases g <;> decide
theorem granuleBits_ge (g : TGx) : 12 ≤ granuleBits g := by cases g <;> decide
theorem contiguousLog_le (g : TGx) (l : Nat) : contiguousLog g l ≤ 7 := by
  cases g <;> simp only [contiguousLog] <;> (try split) <;> omega

theorem leafLevel_pos (c : Cfg) (l : Nat) (h : c.blockOK l = true ∨ l = 3) : 1 ≤ l := by
  rcases h with h | h
  · cases l with
    | zero => unfold Cfg.blockOK at h; split at h <;> simp at h
    | succ n => omega
  · omega

/-- A walk's leaf is at a level where a block is allowed, or at level 3. -/
theorem walkFrom_leaf_level (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (l a : Nat) (d : BitVec 64) (t' : TablePerms),
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, d, t') → c.blockOK l = true ∨ l = 3
  | 0, level, base, t, l, a, d, t', h => by simp only [Cfg.walkFrom, reduceCtorEq] at h
  | fuel + 1, level, base, t, l, a, d, t', h => by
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
          exact walkFrom_leaf_level c m va fuel _ _ _ l a d t' h
        · simp only [e1, e2, ↓reduceIte, Bool.false_eq_true] at h
          by_cases e3 : (d0.toNat.testBit 1 || c.blockOK level) = true
          · have hl : c.blockOK level = true ∨ level = 3 := by
              cases hb : c.blockOK level
              · cases h1' : d0.toNat.testBit 1
                · simp [hb, h1'] at e3
                · right; simp only [h1', Bool.true_and, bne_iff_ne, ne_eq, decide_not,
                    Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at e2
                  simpa using e2
              · exact .inl rfl
            simp only [e3, ↓reduceIte] at h
            split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
              simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
              (obtain ⟨rfl, -⟩ := h; exact hl)
          · simp only [e3, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h

/-- A field below bit `n` only reads bits below `n`. -/
theorem field_congr_low {v v' n : Nat} (h : v % 2 ^ n = v' % 2 ^ n) (hi lo : Nat) (hn : hi < n) :
    field v hi lo = field v' hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < hi + 1 - lo
  · have e := congrArg (fun x => x.testBit (lo + j)) h
    simp only [Nat.testBit_mod_two_pow] at e
    have : lo + j < n := by omega
    simp only [this, decide_true, Bool.true_and] at e
    simp only [hj, decide_true, Bool.true_and, e]
  · simp [hj]

/-- A field from bit `lo ≥ g` up only reads bits at or above `g`. -/
theorem field_congr_high {v v' g : Nat} (h : v >>> g = v' >>> g) (hi lo : Nat) (hlo : g ≤ lo) :
    field v hi lo = field v' hi lo := by
  unfold field
  have : v >>> lo = v' >>> lo := by
    rw [show lo = g + (lo - g) by omega, Nat.shiftRight_add, Nat.shiftRight_add, h]
  rw [this]

theorem mod_congr_le {v v' n k : Nat} (h : v % 2 ^ n = v' % 2 ^ n) (hk : k ≤ n) : v % 2 ^ k = v' % 2
    ^ k := by
  rw [← Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 hk), ← Nat.mod_mod_of_dvd v' (Nat.pow_dvd_pow 2 hk),
      h]

theorem testBit_congr_low {v v' n : Nat} (h : v % 2 ^ n = v' % 2 ^ n) (i : Nat) (hi : i < n) :
    v.testBit i = v'.testBit i := by
  have e := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at e
  exact e

theorem testBit_congr_high {v v' g : Nat} (h : v >>> g = v' >>> g) (i : Nat) (hi : g ≤ i) :
    v.testBit i = v'.testBit i := by
  have e := congrArg (fun x => x.testBit (i - g)) h
  simp only [Nat.testBit_shiftRight, show g + (i - g) = i by omega] at e
  exact e

/-- The output address above the granule only reads VA bits at or above the granule. -/
theorem outputAddr_shift_congr (c : Cfg) (level b d : Nat) {va va' : BitVec 64}
    (h : va.toNat >>> granuleBits c.tgx = va'.toNat >>> granuleBits c.tgx) :
    c.outputAddr level b d va' >>> granuleBits c.tgx = c.outputAddr level b d va >>> granuleBits
        c.tgx := by
  unfold Cfg.outputAddr
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow]
  rw [testBit_congr_high h (granuleBits c.tgx + j) (by omega)]

/-- The output address below bit `n ≥ msb` only reads VA bits below `n`. -/
theorem outputAddr_low (c : Cfg) (level b d n : Nat) {va va' : BitVec 64} (h : va'.toNat % 2 ^ n =
    va.toNat % 2 ^ n)
    (hm : granuleBits c.tgx + stride c.tgx * (3 - level) +
      (if c.contiguous level d = true then contiguousLog c.tgx level else 0) ≤ n) :
    c.outputAddr level b d va' = c.outputAddr level b d va := by
  unfold Cfg.outputAddr
  dsimp only
  rw [mod_congr_le h hm]

theorem leaf_msb_le (c : Cfg) (level d : Nat) (h1 : 1 ≤ level) :
    granuleBits c.tgx + stride c.tgx * (3 - level) +
      (if c.contiguous level d = true then contiguousLog c.tgx level else 0) ≤ 56 := by
  have := contiguousLog_le c.tgx level
  have hg := granuleBits_le c.tgx
  have h3 : 3 - level ≤ 2 := by omega
  have := Nat.mul_le_mul_left (stride c.tgx) h3
  have : stride c.tgx ≤ 13 := by unfold stride; omega
  split <;> omega

/-! ## P11 with the input range below the tag byte -/

/-- **P11** core: tag insensitivity given an input range of at most 56 bits. -/
theorem tagInsensitive' (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64) (hia : c.iaBits
    ≤ 56)
    (htbi : c.tbi = true) (hf : !(acc.fetch && c.tbid) = true) (hv : va.setWidth 56 = va'.setWidth
        56) :
    translate c m acc va' = translate c m acc va := by
  have hv' : va'.toNat % 2 ^ 56 = va.toNat % 2 ^ 56 := by
    have := congrArg BitVec.toNat hv
    simp only [BitVec.toNat_setWidth] at this
    exact this.symm
  have htop : c.addrTop acc = 55 := by
    unfold Cfg.addrTop
    cases h1 : c.tbid <;> cases h2 : acc.fetch <;> simp_all
  have hg := granuleBits_le c.tgx
  have hg' := granuleBits_ge c.tgx
  have hsl : c.startLevel ≤ 3 := startLevel_le c
  apply translate_va_congr
  · unfold Cfg.vaOutOfRange
    simp only [htop]
    split
    · rfl
    · have e55 : upperHalf va' = upperHalf va := testBit_congr_low hv' 55 (by omega)
      rw [e55, field_congr_low hv' 55 c.iaBits (by omega)]
  · apply walkFrom_va_congr
    · intro level base h1 h3
      unfold Cfg.descAddr
      simp only
      split
      · rename_i hs
        rw [field_congr_low hv' (c.iaBits - 1) _ (by omega)]
      · rename_i hs
        have : c.startLevel < level := by
          have : level ≠ c.startLevel := by simpa using hs
          omega
        unfold stride
        rw [field_congr_low hv' _ _ (by
          have : 3 - level ≤ 2 := by omega
          have := Nat.mul_le_mul_right (granuleBits c.tgx - 3) this
          omega)]
    · intro level b d hl
      rw [outputAddr_low c level b d 56 hv' (leaf_msb_le c level d (leafLevel_pos c level hl))]
    · exact Nat.le_refl _
    · exact hsl
  · intro r level a d t hw
    have hl := walkFrom_leaf_level c m va 4 _ _ _ level a d t (by rw [hw])
    exact outputAddr_low c level _ _ 56 hv' (leaf_msb_le c level _ (leafLevel_pos c level hl))


/-! ## P10 with the output size at least one granule -/

/-- **P10** core: page uniformity given an input and an output range of at least one granule. -/
theorem pageUniform' (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64) (hia : granuleBits
    c.tgx ≤ c.iaBits)
    (hoa : granuleBits c.tgx ≤ c.oaBits) (hv : va.toNat >>> granuleBits c.tgx = va'.toNat >>>
        granuleBits c.tgx) :
    (translate c m acc va').reads = (translate c m acc va).reads ∧
    (translate c m acc va').leaf = (translate c m acc va).leaf ∧
    (translate c m acc va').residuals = (translate c m acc va).residuals ∧
    (translate c m acc va').alts.map (fun alt => match alt.outcome with
        | .ok pa a nG gp => ({ alt with outcome := .ok (pa >>> granuleBits c.tgx) a nG gp } : Alt)
        | _ => alt) =
      (translate c m acc va).alts.map (fun alt => match alt.outcome with
        | .ok pa a nG gp => ({ alt with outcome := .ok (pa >>> granuleBits c.tgx) a nG gp } : Alt)
        | _ => alt) := by
  have hv' : va'.toNat >>> granuleBits c.tgx = va.toNat >>> granuleBits c.tgx := hv.symm
  have hg := granuleBits_le c.tgx
  have hearly : c.vaOutOfRange acc va' = c.vaOutOfRange acc va := by
    have e55 : upperHalf va' = upperHalf va := testBit_congr_high hv' 55 (by omega)
    unfold Cfg.vaOutOfRange
    dsimp only
    rw [e55, field_congr_high hv' (c.addrTop acc) c.iaBits hia]
  have hwalk : c.walkFrom m va' 4 c.startLevel c.tableBase0 {} = c.walkFrom m va 4 c.startLevel
      c.tableBase0 {} := by
    apply walkFrom_va_congr
    · intro level base _ _
      unfold Cfg.descAddr
      dsimp only
      rw [field_congr_high hv' _ _ (Nat.le_add_left _ _)]
    · intro level b d _
      unfold Cfg.oaOutOfRange
      rw [show c.oaBits = granuleBits c.tgx + (c.oaBits - granuleBits c.tgx) by omega,
          Nat.shiftRight_add,
        Nat.shiftRight_add, outputAddr_shift_congr c level b d hv]
    · exact Nat.le_refl _
    · exact startLevel_le c
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · have hc' : (c.epd || c.vaOutOfRange acc va' || c.e0pd) = true := by rw [hearly]; exact hc
    rw [translate_noleaf c m acc va hc, translate_noleaf c m acc va' hc']
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hc' : ¬(c.epd || c.vaOutOfRange acc va' || c.e0pd) = true := by rw [hearly]; exact hc
    rw [translate_walkErr c m acc va hc hw, translate_walkErr c m acc va' hc' (by rw [hwalk, hw])]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hc' : ¬(c.epd || c.vaOutOfRange acc va' || c.e0pd) = true := by rw [hearly]; exact hc
    obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, hafw, hdbw, he1⟩ := translate_ok_shape c m acc va
        hc hw
    obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', hafw', hdbw', he2⟩ :=
      translate_ok_shape c m acc va' hc' (by rw [hwalk, hw])
    obtain rfl : al' = al := hal'.trans hal.symm
    obtain rfl : pf' = pf := hpf'.trans hpf.symm
    obtain rfl : idv' = idv := hidv'.trans hidv.symm
    obtain rfl : afw' = afw := hafw'.trans hafw.symm
    obtain rfl : dbw' = dbw := hdbw'.trans hdbw.symm
    rw [he1, he2]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hpa := outputAddr_shift_congr c level (c.leafBase level d.toNat) d.toNat hv
    cases al' <;> cases idv' <;> cases pf' <;> cases afw' <;> cases dbw' <;>
      simp [fAlts, okAltOf, hpa]


/-- **P11** (d2.4). -/
theorem tagInsensitive : TagInsensitive := by
  intro c m acc va va' hwf htbi hf hv
  exact tagInsensitive' c m acc va va' (by unfold Cfg.iaBits; have := hwf.1; omega) htbi hf hv


/-- **P10** (d2.5). -/
theorem pageUniform : PageUniform := by
  intro c m acc va va' hwf hv
  exact pageUniform' c m acc va va' hwf.2.1 hwf.2.2 hv

end IsaWitness.Std.Translate
