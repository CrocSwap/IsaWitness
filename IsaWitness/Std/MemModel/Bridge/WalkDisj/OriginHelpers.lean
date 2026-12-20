/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.TranslateOrigins

@[expose] public noncomputable section
/-!
# D2731: `TakenMem` leaf-update preservation and same-page `IsEl0DataByte` / `OkWritePage` helpers

* `takenMem_applyUpdate`: applying any `LeafUpdate` from `translate c (memOf {s with mem := m})`
  preserves `TakenMem s` (both 8-byte alignment disjointness for other descriptors and `DescStep`
  transitivity for the updated descriptor).
* `translate_ok_page_el0DataByte`: if `translate c (memOf u) (accessOf acc aligned) va` has an
  `.ok pa ...` alternative with `acc.acctype ≠ IFETCH`, `(acc.read ∨ acc.write)`, and
  `va.toNat % 4096 + i < 4096` (and `12 ≤ c.iaBits`), then `IsEl0DataByte u (pa + i)` (and
  `OkWritePage u (pa + i)` when `acc.write = true`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

/-! ## 8-byte alignment of descriptor addresses -/

private theorem granuleBits_ge_12' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem tableBase0_mod8 (c : Cfg) : c.tableBase0 % 8 = 0 := by
  unfold Cfg.tableBase0
  dsimp only
  split
  · rw [Nat.shiftLeft_eq]
    have hd : 8 ∣ 2 ^ max (c.iaBits - ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx) + 3) 6 :=
      Nat.pow_dvd_pow 2 (m := 3) (by omega)
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
  · rw [Nat.shiftLeft_eq]
    have hd : 8 ∣ 2 ^ (c.iaBits - ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx) + 3) :=
      Nat.pow_dvd_pow 2 (m := 3) (by omega)
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd (Nat.dvd_mul_left _ _))

private theorem nextTable_mod8 (c : Cfg) (d : Nat) : c.nextTable d % 8 = 0 := by
  unfold Cfg.nextTable
  dsimp only
  have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12' c.tgx
  have hlo : ∀ k < 3, (field d 47 (granuleBits c.tgx) <<< granuleBits c.tgx).testBit k = false := by
    intro k hk; rw [Nat.testBit_shiftLeft]; simp [show ¬(granuleBits c.tgx ≤ k) by omega]
  have hmod : ∀ n : Nat, (∀ k < 3, n.testBit k = false) → n % 8 = 0 := by
    intro n hn
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow (j := 3)]
    by_cases hk : k < 3
    · simp [hk, hn k hk]
    · simp [hk]
  apply hmod
  intro k hk
  split
  · rw [Nat.testBit_or, hlo k hk, Nat.testBit_shiftLeft]
    simp [show ¬(48 ≤ k) by omega]
  · exact hlo k hk

private theorem descAddr_mod8 (c : Cfg) (level base : Nat) (va : BitVec 64) (hb : base % 8 = 0) :
    c.descAddr level base va % 8 = 0 := by
  unfold Cfg.descAddr
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow (j := 3)]
  by_cases hk : k < 3
  · simp only [hk, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬(3 ≤ k) by omega, decide_false, Bool.false_and, Bool.or_false, Nat.zero_testBit]
    have hb' : (base % 2 ^ 3).testBit k = false := by rw [hb]; simp
    rw [Nat.testBit_mod_two_pow] at hb'
    simpa [hk] using hb'
  · simp [hk]

private theorem walkFrom_reads_mod8 (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms), base % 8 = 0 →
      ∀ d ∈ (c.walkFrom m va fuel level base t).1, d % 8 = 0
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, level, base, t, hb, d, hd => by
    unfold Cfg.walkFrom at hd
    dsimp only at hd
    split at hd
    · cases hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact descAddr_mod8 c level base va hb
      · split at hd
        · cases hd
        · split at hd
          · exact walkFrom_reads_mod8 c m va fuel (level + 1) _ _ (nextTable_mod8 c _) d hd
          · split at hd
            · repeat (split at hd <;> try cases hd)
            · cases hd

theorem translate_reads_mod8 (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {d : Nat} (hd : d ∈ (translate c m acc va).reads) : d % 8 = 0 := by
  unfold translate at hd
  split at hd
  · cases hd
  · generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w at hd
    rcases w with ⟨reads, res⟩
    have hmem : d ∈ (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).1 := by
      rw [hw]; cases res <;> exact hd
    exact walkFrom_reads_mod8 c m va 4 c.startLevel c.tableBase0 {} (tableBase0_mod8 c) d hmem

/-! ## `applyUpdate` byte-level lemmas and `takenMem_applyUpdate` -/

private theorem applyUpdate_get?_ne (ee : Bool) (m : Mem) (u : LeafUpdate) {a : Nat}
    (h : a < u.addr ∨ u.addr + 8 ≤ a) :
    (applyUpdate ee m (some u)).get? a = m.get? a := by
  unfold applyUpdate
  have : ∀ (k : Nat) (acc : Mem), k ≤ 8 →
      acc.get? a = m.get? a →
      ((List.range k).foldl (fun m i =>
        let sh := 8 * (if ee then 7 - i else i)
        m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) acc).get? a = m.get? a := by
    intro k
    induction k with
    | zero => intro acc _ ha; exact ha
    | succ k ih =>
      intro acc hk ha
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hne : u.addr + k ≠ a := by omega
      simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
      rw [← Std.ExtHashMap.get?_eq_getElem?]
      exact ih acc (by omega) ha
  exact this 8 m (Nat.le_refl 8) rfl

private theorem applyUpdate_get?_in (ee : Bool) (m : Mem) (u : LeafUpdate) {i : Nat} (hi : i < 8) :
    (applyUpdate ee m (some u)).get? (u.addr + i) =
      some (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i)))) := by
  unfold applyUpdate
  have : ∀ (k : Nat) (acc : Mem), k ≤ 8 → i < k →
      ((List.range k).foldl (fun m j =>
        let sh := 8 * (if ee then 7 - j else j)
        m.insert (u.addr + j) (BitVec.ofNat 8 (u.new.toNat >>> sh))) acc).get? (u.addr + i) =
      some (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i)))) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro acc hk hik
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases heq : k = i
      · subst heq; simp [Std.ExtHashMap.get?_eq_getElem?]
      · have hne : u.addr + k ≠ u.addr + i := by omega
        simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
        rw [← Std.ExtHashMap.get?_eq_getElem?]
        exact ih acc (by omega) (by omega)
  exact this 8 m (Nat.le_refl 8) hi

private theorem applyUpdate_isSome (ee : Bool) (m : Mem) (u : LeafUpdate) {a : Nat}
    (h : (m.get? a).isSome) : ((applyUpdate ee m (some u)).get? a).isSome := by
  by_cases hin : u.addr ≤ a ∧ a < u.addr + 8
  · have hget := applyUpdate_get?_in ee m u (i := a - u.addr) (by omega)
    rw [show u.addr + (a - u.addr) = a by omega] at hget
    rw [hget]; rfl
  · rw [applyUpdate_get?_ne ee m u (by omega)]; exact h

private theorem readDesc_applyUpdate_eq (ee : Bool) (m : Mem) (u : LeafUpdate) :
    readDesc (fun a => (applyUpdate ee m (some u)).getD a 0) ee u.addr = u.new := by
  unfold readDesc
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < 64
  · simp only [hk, decide_true, Bool.true_and]
    have hbyte : ∀ j < 8,
        ((applyUpdate ee m (some u)).getD (u.addr + j) 0).toNat =
        (u.new.toNat >>> (8 * (if ee then 7 - j else j))) % 256 := by
      intro j hj
      rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
          applyUpdate_get?_in ee m u hj]
      simp [BitVec.toNat_ofNat]
    have hfold : ∀ (sh : Nat → Nat) (n : Nat) (acc : Nat),
        ((List.range n).foldl (fun acc j =>
          acc ||| ((applyUpdate ee m (some u)).getD (u.addr + j) 0).toNat <<< sh j) acc).testBit k =
        (acc.testBit k || (List.range n).any (fun j =>
          (((applyUpdate ee m (some u)).getD (u.addr + j) 0).toNat <<< sh j).testBit k)) := by
      intro sh n
      induction n with
      | zero => intro acc; simp
      | succ n ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            Nat.testBit_or, ih acc, Bool.or_assoc]
    cases ee
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbyte ⊢
      rw [hfold (fun j => 8 * j) 8 0]
      simp only [Nat.zero_testBit, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨j, hj, htb⟩
        rw [hbyte j hj, Nat.testBit_shiftLeft] at htb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
        rw [Nat.testBit_mod_two_pow (j := 8), Nat.testBit_shiftRight] at htb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
        have : 8 * j + (k - 8 * j) = k := by omega
        rw [this] at htb; exact htb.2.2
      · intro htb
        refine ⟨k / 8, by omega, ?_⟩
        rw [hbyte (k / 8) (by omega), Nat.testBit_shiftLeft,
            Nat.testBit_mod_two_pow (j := 8), Nat.testBit_shiftRight]
        have h1 : 8 * (k / 8) ≤ k := by omega
        have h2 : k - 8 * (k / 8) < 8 := by omega
        have h3 : 8 * (k / 8) + (k - 8 * (k / 8)) = k := by omega
        simp [h1, h2, h3, htb]
    · simp only [↓reduceIte] at hbyte ⊢
      rw [hfold (fun j => 8 * (7 - j)) 8 0]
      simp only [Nat.zero_testBit, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨j, hj, htb⟩
        rw [hbyte j hj, Nat.testBit_shiftLeft] at htb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
        rw [Nat.testBit_mod_two_pow (j := 8), Nat.testBit_shiftRight] at htb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
        have : 8 * (7 - j) + (k - 8 * (7 - j)) = k := by omega
        rw [this] at htb; exact htb.2.2
      · intro htb
        refine ⟨7 - k / 8, by omega, ?_⟩
        rw [hbyte (7 - k / 8) (by omega), Nat.testBit_shiftLeft,
            Nat.testBit_mod_two_pow (j := 8), Nat.testBit_shiftRight]
        have h0 : 7 - (7 - k / 8) = k / 8 := by omega
        rw [h0]
        have h1 : 8 * (k / 8) ≤ k := by omega
        have h2 : k - 8 * (k / 8) < 8 := by omega
        have h3 : 8 * (k / 8) + (k - 8 * (k / 8)) = k := by omega
        simp [h1, h2, h3, htb]
  · simp only [hk, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.new.isLt
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem bit_mask7 (k : Fin 64) : (2 ^ 64 - 1 - 128).testBit k.val = (k.val != 7) := by
  revert k; decide

private theorem bit_mask10 (k : Fin 64) : (1024 : Nat).testBit k.val = (k.val == 10) := by
  revert k; decide

private theorem leafUpdate_descStep {c : Cfg} {a : Nat} {d : BitVec 64} {af db : Bool}
    {u : LeafUpdate} (hu : leafUpdate a d af db = some u)
    (haf : af = true → c.ha = true) (hdb : db = true → c.dbmWritable d.toNat = true) :
    u.addr = a ∧ DescStep c d u.new := by
  unfold leafUpdate at hu
  dsimp only at hu
  by_cases hne : ((if db then (if af then d ||| (1#64 <<< 10) else d) &&& ~~~(1#64 <<< 7)
      else if af then d ||| (1#64 <<< 10) else d) != d) = true
  · simp only [hne, ↓reduceIte] at hu
    simp only [Option.some.injEq] at hu
    subst hu
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk7 hk10
      cases af <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [BitVec.toNat_and, Nat.testBit_and]
        have hbit : (~~~(1#64 <<< 7)).toNat.testBit k = true ∨ 64 ≤ k := by
          by_cases h64 : k < 64
          · left
            have : (~~~(1#64 <<< 7)).toNat = 2 ^ 64 - 1 - 128 := by decide
            rw [this]
            have h1 : (2 ^ 64 - 1 - 128).testBit k = (k != 7) := bit_mask7 ⟨k, h64⟩
            rw [h1]; exact bne_iff_ne.mpr hk7
          · right; omega
        rcases hbit with h | h
        · rw [h]; simp
        · have hd0 : d.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) h))
          rw [hd0]; simp
      · rw [BitVec.toNat_or, Nat.testBit_or]
        have : (1#64 <<< 10).toNat.testBit k = false := by
          have h10 : (1#64 <<< 10).toNat = 1024 := by decide
          rw [h10]
          by_cases h64 : k < 64
          · have h1 : (1024 : Nat).testBit k = (k == 10) := bit_mask10 ⟨k, h64⟩
            rw [h1]; exact beq_false_of_ne hk10
          · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1024 < 2 ^ 64)
              (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this]; simp
      · rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_or, Nat.testBit_or]
        have h10 : (1#64 <<< 10).toNat.testBit k = false := by
          have : (1#64 <<< 10).toNat = 1024 := by decide
          rw [this]
          by_cases h64 : k < 64
          · have h1 : (1024 : Nat).testBit k = (k == 10) := bit_mask10 ⟨k, h64⟩
            rw [h1]; exact beq_false_of_ne hk10
          · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1024 < 2 ^ 64)
              (Nat.pow_le_pow_right (by decide) (by omega)))
        have h7 : (~~~(1#64 <<< 7)).toNat.testBit k = true ∨ 64 ≤ k := by
          by_cases h64 : k < 64
          · left
            have : (~~~(1#64 <<< 7)).toNat = 2 ^ 64 - 1 - 128 := by decide
            rw [this]
            have h1 : (2 ^ 64 - 1 - 128).testBit k = (k != 7) := bit_mask7 ⟨k, h64⟩
            rw [h1]; exact bne_iff_ne.mpr hk7
          · right; omega
        rcases h7 with h | h
        · rw [h10, h]; simp
        · have hd0 : d.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) h))
          rw [hd0, h10]; simp
    · intro h10
      cases af <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h10
      · rw [BitVec.toNat_and, Nat.testBit_and, h10]; decide
      · rw [BitVec.toNat_or, Nat.testBit_or, h10]; rfl
      · rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_or, Nat.testBit_or, h10]; decide
    · intro hha
      have haf0 : af = false := by
        cases af with
        | false => rfl
        | true => rw [haf rfl] at hha; cases hha
      subst haf0
      cases db <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [BitVec.toNat_and, Nat.testBit_and]
        have : (~~~(1#64 <<< 7)).toNat.testBit 10 = true := by decide
        rw [this]; simp
    · cases db with
      | true => exact Or.inl (hdb rfl)
      | false =>
        right
        cases af <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [BitVec.toNat_or, Nat.testBit_or]
          have : (1#64 <<< 10).toNat.testBit 7 = false := by decide
          rw [this]; simp
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hu; cases hu

/-- Applying any `LeafUpdate` from an in-scope translation preserves `TakenMem s` (assuming uniform
walk endianness `ee` and uniform `ha`/`hd` across EL0 `cfgAt`s in `s`). -/
theorem takenMem_applyUpdate {s : State} {m : Mem} (hinv : TakenMem s m)
    {va : BitVec 64} {c : Cfg} {ac : Access} {alt : Alt}
    (hc : cfgAt s va = some c)
    (halt : alt ∈ (translate c (fun a => m.getD a 0) ac va).alts)
    (hee : ∀ x c', cfgAt s x = some c' → c'.ee = c.ee ∧ c'.ha = c.ha ∧ c'.hd = c.hd) :
    TakenMem s (applyUpdate c.ee m alt.update) := by
  cases hu : alt.update with
  | none => exact hinv
  | some u =>
    have hwa : u.addr ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).reads := by
      have h1 := update_addr_mem_reads c (memOf {s with mem := m}) ac va halt hu
      rwa [takenInv_reads_eq hinv hc] at h1
    have humod : u.addr % 8 = 0 := translate_reads_mod8 c (memOf s) ⟨false, true, false, true⟩ va hwa
    -- Extract `DescStep c (readDesc m c.ee u.addr) u.new` from `alt ∈ translate.alts`
    have hstep_u : DescStep c (readDesc (fun a => m.getD a 0) c.ee u.addr) u.new := by
      unfold translate at halt
      split at halt
      · simp only [List.mem_singleton] at halt; rw [halt] at hu; cases hu
      · generalize hw : c.walkFrom (fun a => m.getD a 0) va 4 c.startLevel c.tableBase0 {} = w at halt
        rcases w with ⟨reads, res⟩
        cases res with
        | error e => simp only [List.mem_singleton] at halt; rw [halt] at hu; cases hu
        | ok leaf =>
          rcases leaf with ⟨level, a, d, t⟩
          -- `d = readDesc (fun a => m.getD a 0) c.ee a` from `walkFrom`!
          have hd_eq : d = readDesc (fun a => m.getD a 0) c.ee a := by
            have aux : ∀ (fuel lv bs : Nat) (tp : TablePerms),
                (c.walkFrom (fun a => m.getD a 0) va fuel lv bs tp).2 = .ok (level, a, d, t) →
                d = readDesc (fun a => m.getD a 0) c.ee a := by
              intro fuel
              induction fuel with
              | zero => intro _ _ _ h; simp [Cfg.walkFrom] at h
              | succ fuel ih =>
                intro lv bs tp h
                unfold Cfg.walkFrom at h; dsimp only at h
                split at h
                · simp at h
                · split at h
                  · simp at h
                  · split at h
                    · exact ih _ _ _ h
                    · split at h
                      · split at h
                        · simp at h
                        · split at h
                          · simp at h
                          · split at h
                            · simp at h
                            · split at h
                              · simp at h
                              · simp at h; rcases h with ⟨_, rfl, rfl, _⟩; rfl
                      · simp at h
            exact aux 4 c.startLevel c.tableBase0 {} (by rw [hw])
          dsimp only at halt
          -- Every `alt ∈ alts` has `alt.update = leafUpdate a d af db` with `af → c.ha`, `db → c.dbmWritable d`
          have hmem_lu : ∃ af db, alt.update = leafUpdate a d af db ∧
              (af = true → c.ha = true) ∧ (db = true → c.dbmWritable d.toNat = true) := by
            have hflat : ∀ (fk : FaultKind),
                alt ∈ List.flatMap (fun af => List.map (fun db => { outcome := Outcome.fault fk level, update := leafUpdate a d af db })
                  (if (fk == FaultKind.alignment && (c.dbmWritable d.toNat && ac.write)) = true then [false, true] else [false]))
                  (if (c.ha && !d.toNat.testBit 10) = true then [false, true] else [false]) →
                ∃ af db, alt.update = leafUpdate a d af db ∧
                  (af = true → c.ha = true) ∧ (db = true → c.dbmWritable d.toNat = true) := by
              intro fk h
              simp only [List.mem_flatMap, List.mem_map] at h
              obtain ⟨af, haf, db, hdb, rfl⟩ := h
              refine ⟨af, db, rfl, ?_, ?_⟩
              · intro h1; subst h1
                split at haf
                · rename_i hc1; exact (Bool.and_eq_true _ _).mp hc1 |>.1
                · simp at haf
              · intro h1; subst h1
                split at hdb
                · rename_i hc1; exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc1 |>.2) |>.1
                · simp at hdb
            have hok_alt : alt.update = leafUpdate a d c.ha (c.dbmWritable d.toNat && ac.write) →
                ∃ af db, alt.update = leafUpdate a d af db ∧
                  (af = true → c.ha = true) ∧ (db = true → c.dbmWritable d.toNat = true) := by
              intro h
              exact ⟨c.ha, c.dbmWritable d.toNat && ac.write, h, fun h => h,
                fun h => (Bool.and_eq_true _ _).mp h |>.1⟩
            split at halt
            · exact hflat .alignment halt
            · split at halt
              · rw [List.mem_append, List.mem_singleton] at halt
                rcases halt with h1 | h2
                · exact hflat .permission h1
                · exact hok_alt (congrArg Alt.update h2)
              · by_cases hp : (if ac.fetch = true then !(c.el0Perms t d.toNat).x
                    else ac.read && !(c.el0Perms t d.toNat).r || ac.write && !(c.el0Perms t d.toNat).w) = true
                · simp only [hp, ↓reduceIte] at halt; exact hflat .permission halt
                · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at halt
                  exact hok_alt (congrArg Alt.update halt)
          obtain ⟨af, db, hlu, haf, hdb⟩ := hmem_lu
          rw [hlu] at hu
          obtain ⟨rfl, hds⟩ := leafUpdate_descStep hu haf hdb
          rwa [← hd_eq]
    refine ⟨rfl, ?_, ?_, fun a ha => applyUpdate_isSome c.ee m u (hinv.2.2.2 a ha)⟩
    · intro a hne
      by_cases hin : u.addr ≤ a ∧ a < u.addr + 8
      · exact Or.inr ⟨va, c, ⟨false, true, false, true⟩, hc, u.addr, hwa, hin.1, hin.2⟩
      · have heq := applyUpdate_get?_ne c.ee m u (a := a) (by omega)
        exact hinv.2.1 a (by rwa [← heq])
    · intro x c' acc' hc' d' hd'
      have ⟨hee', hha', hhd'⟩ := hee x c' hc'
      have hdmod : d' % 8 = 0 := translate_reads_mod8 c' (memOf s) acc' x hd'
      by_cases heq : d' = u.addr
      · subst heq
        have hold := hinv.2.2.1 x c' acc' hc' u.addr hd'
        have hnew : readDesc (memOf {s with mem := applyUpdate c.ee m (some u)}) c'.ee u.addr = u.new := by
          rw [hee']; exact readDesc_applyUpdate_eq c.ee m u
        rw [hnew]
        have hstep' : DescStep c' (readDesc (memOf {s with mem := m}) c'.ee u.addr) u.new := by
          rw [hee']
          refine ⟨hstep_u.1, hstep_u.2.1, fun h => hstep_u.2.2.1 (by rwa [← hha']), ?_⟩
          rcases hstep_u.2.2.2 with hdbm | h7
          · left; unfold Cfg.dbmWritable at hdbm ⊢; rwa [hha', hhd']
          · exact Or.inr h7
        exact descStep_trans hold hstep'
      · have hdisj : ∀ i < 8, d' + i < u.addr ∨ u.addr + 8 ≤ d' + i := by omega
        have hsame : ∀ i < 8,
            (memOf {s with mem := applyUpdate c.ee m (some u)}) (d' + i) =
            (memOf {s with mem := m}) (d' + i) := by
          intro i hi
          unfold memOf; dsimp only
          rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
              ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
              applyUpdate_get?_ne c.ee m u (hdisj i hi)]
        rw [readDesc_eq_of_bytes hsame]
        exact hinv.2.2.1 x c' acc' hc' d' hd'

end IsaWitness.Std.MemModel.Bridge.WalkDisj
