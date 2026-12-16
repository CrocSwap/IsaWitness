/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts

/-!
# `Release.TwoRun.TablesPres`: `TablesPublic` preservation across AF/DBM updates (D1678)

Proves two pure translation-table facts for the `MemReadPair` discharge:
1. `applyUpdate_get?_agree`: identical hardware leaf updates (`applyUpdate ee _ u`) preserve
   low-equivalence on `pubMem`.
2. `tablesPublic_applyUpdate`: any hardware AF/DBM leaf update `alt.update` produced by
   `translate c₀ (memOf s) acc₀ va₀` preserves `TablesPublic pubMem` (unconditional given uniform
   walk endianness `hee`: all
   EL0 `cfgAt s va` share the walk endianness `c₀.ee`), because `leafUpdate` modifies only bits
   7 (AP[2]/DBM) and 10 (AF) of an 8-byte-aligned descriptor, leaving bits 0, 1, and `nextTable`
   (bits ≥ 12) untouched, so every walk reads the exact same descriptor addresses.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-! ## `applyUpdate` memory helpers -/

private theorem foldl_insert_get?_agree {pubMem : Nat → Prop} (f : Nat → Nat) (v : Nat → BitVec 8) :
    ∀ (xs : List Nat) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)),
      (∀ pa, pubMem pa → m₁.get? pa = m₂.get? pa) →
      ∀ pa, pubMem pa →
        (xs.foldl (fun m i => m.insert (f i) (v i)) m₁).get? pa =
        (xs.foldl (fun m i => m.insert (f i) (v i)) m₂).get? pa
  | [], _, _, h, pa, hp => h pa hp
  | x :: xs, m₁, m₂, h, pa, hp =>
    foldl_insert_get?_agree f v xs (m₁.insert (f x) (v x)) (m₂.insert (f x) (v x))
      (fun q hq => by
        simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · simpa only [Std.ExtHashMap.get?_eq_getElem?] using h q hq)
      pa hp

/-- Identical hardware leaf updates preserve memory agreement on `pubMem`. -/
theorem applyUpdate_get?_agree {ee : Bool} {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    {pubMem : Nat → Prop} (h : ∀ pa, pubMem pa → m₁.get? pa = m₂.get? pa)
    (u : Option LeafUpdate) :
    ∀ pa, pubMem pa → (applyUpdate ee m₁ u).get? pa = (applyUpdate ee m₂ u).get? pa := by
  cases u with
  | none => exact h
  | some u =>
    exact foldl_insert_get?_agree (fun i => u.addr + i)
      (fun i => BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i))))
      (List.range 8) m₁ m₂ h

private theorem foldl_insert_get?_ne (f : Nat → Nat) (v : Nat → BitVec 8) :
    ∀ (xs : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat),
      (∀ i ∈ xs, f i ≠ pa) →
      (xs.foldl (fun m i => m.insert (f i) (v i)) m).get? pa = m.get? pa
  | [], _, _, _ => rfl
  | x :: xs, m, pa, hne => by
    rw [List.foldl_cons, foldl_insert_get?_ne f v xs _ pa
      (fun i hi => hne i (List.mem_cons_of_mem x hi))]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hx : (f x == pa) = false := beq_false_of_ne (hne x (List.mem_cons_self ..))
    rw [hx]
    rfl

private theorem foldl_insert_get?_mem (f : Nat → Nat) (v : Nat → BitVec 8)
    (hinj : ∀ i j, f i = f j → i = j) :
    ∀ (xs : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (j : Nat),
      j ∈ xs → xs.Nodup →
      (xs.foldl (fun m i => m.insert (f i) (v i)) m).get? (f j) = some (v j)
  | [], _, _, hj, _ => nomatch hj
  | x :: xs, m, j, hj, hnd => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [List.foldl_cons, foldl_insert_get?_ne f v xs _ (f j)
        (fun i hi heq => hnd.1 (hinj i j heq ▸ hi))]
      simp [Std.ExtHashMap.get?_eq_getElem?]
    · exact foldl_insert_get?_mem f v hinj xs _ j hj' hnd.2

theorem applyUpdate_memOf_ne {ee : Bool} {s : State} {u : LeafUpdate} {pa : Nat}
    (hne : ∀ i < 8, u.addr + i ≠ pa) :
    memOf { s with mem := applyUpdate ee s.mem (some u) } pa = memOf s pa := by
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  rw [applyUpdate, foldl_insert_get?_ne (fun i => u.addr + i) _ (List.range 8) s.mem pa
    (fun i hi => hne i (List.mem_range.mp hi))]

theorem applyUpdate_memOf_hit {ee : Bool} {s : State} {u : LeafUpdate} {j : Nat} (hj : j < 8) :
    memOf { s with mem := applyUpdate ee s.mem (some u) } (u.addr + j) =
      BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - j else j))) := by
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  rw [applyUpdate, foldl_insert_get?_mem (fun i => u.addr + i) _
    (fun _ _ h => Nat.add_left_cancel h) (List.range 8) s.mem j (List.mem_range.mpr hj)
    List.nodup_range]
  rfl

private theorem byte_slot_testBit (x s k : Nat) :
    (((x >>> s) % 2 ^ 8) <<< s).testBit k = (decide (s ≤ k ∧ k < s + 8) && x.testBit k) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ k
  · by_cases h2 : k - s < 8
    · have : s + (k - s) = k := by omega
      simp [h1, h2, show k < s + 8 by omega, this]
    · simp [h1, h2, show ¬(k < s + 8) by omega]
  · simp [h1]

private theorem byte_slot0_testBit (x k : Nat) :
    (x % 2 ^ 8).testBit k = (decide (k < 8) && x.testBit k) := by
  simpa only [Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.zero_le, true_and, Nat.zero_add] using
    byte_slot_testBit x 0 k

private theorem nat_byte_reassemble_le (x k : Nat) (hk : k < 64) :
    (((x % 2 ^ 8) ||| (((x >>> 8) % 2 ^ 8) <<< 8) ||| (((x >>> 16) % 2 ^ 8) <<< 16) |||
      (((x >>> 24) % 2 ^ 8) <<< 24) ||| (((x >>> 32) % 2 ^ 8) <<< 32) |||
      (((x >>> 40) % 2 ^ 8) <<< 40) ||| (((x >>> 48) % 2 ^ 8) <<< 48) |||
      (((x >>> 56) % 2 ^ 8) <<< 56)).testBit k) = x.testBit k := by
  simp only [Nat.testBit_or, byte_slot0_testBit, byte_slot_testBit]
  cases hb : x.testBit k
  · simp
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem nat_byte_reassemble_be (x k : Nat) (hk : k < 64) :
    (((((x >>> 56) % 2 ^ 8) <<< 56) ||| (((x >>> 48) % 2 ^ 8) <<< 48) |||
      (((x >>> 40) % 2 ^ 8) <<< 40) ||| (((x >>> 32) % 2 ^ 8) <<< 32) |||
      (((x >>> 24) % 2 ^ 8) <<< 24) ||| (((x >>> 16) % 2 ^ 8) <<< 16) |||
      (((x >>> 8) % 2 ^ 8) <<< 8) ||| (x % 2 ^ 8)).testBit k) = x.testBit k := by
  simp only [Nat.testBit_or, byte_slot0_testBit, byte_slot_testBit]
  cases hb : x.testBit k
  · simp
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem testBit_readDesc_applyUpdate_hit (ee : Bool) (s : State) (u : LeafUpdate) :
    readDesc (memOf { s with mem := applyUpdate ee s.mem (some u) }) ee u.addr = u.new := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h0 : memOf { s with mem := applyUpdate ee s.mem (some u) } u.addr =
      BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 else 0))) := by
    simpa only [Nat.add_zero, Nat.sub_zero] using applyUpdate_memOf_hit (ee := ee) (s := s)
      (u := u) (j := 0) (by omega)
  simp only [readDesc, List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
    Nat.add_zero, h0, applyUpdate_memOf_hit (by omega : 1 < 8),
    applyUpdate_memOf_hit (by omega : 2 < 8), applyUpdate_memOf_hit (by omega : 3 < 8),
    applyUpdate_memOf_hit (by omega : 4 < 8), applyUpdate_memOf_hit (by omega : 5 < 8),
    applyUpdate_memOf_hit (by omega : 6 < 8), applyUpdate_memOf_hit (by omega : 7 < 8),
    BitVec.getLsbD, BitVec.toNat_ofNat, Nat.zero_or, Nat.testBit_mod_two_pow, hk,
    decide_true, Bool.true_and]
  cases ee
  · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.shiftRight_zero,
      Nat.shiftLeft_zero] using nat_byte_reassemble_le u.new.toNat k hk
  · simpa only [↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.shiftRight_zero,
      Nat.shiftLeft_zero] using nat_byte_reassemble_be u.new.toNat k hk

/-! ## Descriptor address alignment (`% 8 = 0`) -/

private theorem shiftLeft_mod8 (n k : Nat) (hk : 3 ≤ k) : (n <<< k) % 8 = 0 := by
  rw [Nat.shiftLeft_eq]
  have h8 : 8 ∣ 2 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.pow_add]
    exact Nat.dvd_mul_right 8 (2 ^ m)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 (Nat.dvd_mul_left (2 ^ k) n))

private theorem or_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a ||| b) % 8 = 0 := by
  have ha' : a = (a / 8) <<< 3 := by rw [Nat.shiftLeft_eq]; omega
  have hb' : b = (b / 8) <<< 3 := by rw [Nat.shiftLeft_eq]; omega
  rw [ha', hb', ← Nat.shiftLeft_or_distrib]
  exact shiftLeft_mod8 _ 3 (Nat.le_refl 3)

theorem tableBase0_mod8 (c : Cfg) : c.tableBase0 % 8 = 0 := by
  unfold Cfg.tableBase0
  split
  · exact shiftLeft_mod8 _ _ (by omega)
  · exact shiftLeft_mod8 _ _ (by omega)

theorem nextTable_mod8 (c : Cfg) (d : Nat) : c.nextTable d % 8 = 0 := by
  unfold Cfg.nextTable
  have hg : 3 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  split
  · exact or_mod8 (shiftLeft_mod8 _ _ hg) (shiftLeft_mod8 _ _ (by omega))
  · exact shiftLeft_mod8 _ _ hg

theorem descAddr_mod8 (c : Cfg) (level base : Nat) (va : BitVec 64) (hb : base % 8 = 0) :
    c.descAddr level base va % 8 = 0 :=
  or_mod8 hb (shiftLeft_mod8 _ _ (by omega))

/-! ## `leafUpdate` preserves bits 0, 1, and `nextTable` -/

private theorem leafUpdate_preserves_bits {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (hu : leafUpdate a d af db = some u) :
    u.addr = a ∧ u.old = d ∧
    ∀ k < 64, k ≠ 7 → k ≠ 10 → u.new.toNat.testBit k = d.toNat.testBit k := by
  unfold leafUpdate at hu
  dsimp only at hu
  let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
  let n2 : BitVec 64 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
  have hu' : (if (n2 != d) = true then some { addr := a, old := d, new := n2 } else none) =
      some u := hu
  by_cases hne : (n2 != d) = true
  · simp only [hne, ↓reduceIte, Option.some.injEq] at hu'
    subst hu'
    refine ⟨rfl, rfl, fun k hk h7 h10 => ?_⟩
    have h10b : Nat.testBit 1024 k = false := by
      have hall : ∀ m : Fin 64, m.val ≠ 10 → Nat.testBit 1024 m.val = false := by decide
      exact hall ⟨k, hk⟩ h10
    have h7b : Nat.testBit 18446744073709551487 k = true := by
      have hall : ∀ m : Fin 64, m.val ≠ 7 →
          Nat.testBit 18446744073709551487 m.val = true := by decide
      exact hall ⟨k, hk⟩ h7
    dsimp only [n2, n1]
    cases af <;> cases db <;>
      simp [BitVec.toNat_or, BitVec.toNat_and, Nat.testBit_or, Nat.testBit_and, h10b, h7b]
  · simp only [hne] at hu'
    cases hu'

private theorem field_eq_of_testBit {x y hi lo : Nat} (hle : lo ≤ hi)
    (h : ∀ k, lo ≤ k → k ≤ hi → x.testBit k = y.testBit k) :
    field x hi lo = field y hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi' : i < hi + 1 - lo
  · rw [show (decide (i < hi + 1 - lo)) = true from decide_eq_true hi']
    simp only [Bool.true_and]
    exact h (lo + i) (by omega) (by omega)
  · rw [show (decide (i < hi + 1 - lo)) = false from decide_eq_false hi']
    simp only [Bool.false_and]

private theorem nextTable_eq_of_bits (c : Cfg) {x y : Nat}
    (h : ∀ k < 64, k ≠ 7 → k ≠ 10 → x.testBit k = y.testBit k) :
    c.nextTable x = c.nextTable y := by
  unfold Cfg.nextTable
  dsimp only
  have hg : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have hg47 : granuleBits c.tgx ≤ 47 := by cases c.tgx <;> decide
  have hlo : field x 47 (granuleBits c.tgx) = field y 47 (granuleBits c.tgx) :=
    field_eq_of_testBit hg47 fun k h1 h2 => h k (by omega) (by omega) (by omega)
  have hhi : field x 15 12 = field y 15 12 :=
    field_eq_of_testBit (by omega) fun k h1 h2 => h k (by omega) (by omega) (by omega)
  rw [hlo, hhi]

private theorem walkFrom_ok_spec (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t lvl a d tp, base % 8 = 0 →
      (c.walkFrom m va fuel level base t).2 = .ok (lvl, a, d, tp) →
      a % 8 = 0 ∧ d = readDesc m c.ee a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, lvl, a, d, tp, hb, h => by
    unfold Cfg.walkFrom at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact walkFrom_ok_spec c m va fuel (level + 1) (c.nextTable _) _ lvl a d tp
            (nextTable_mod8 c _) h
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases h
                    exact ⟨descAddr_mod8 c level base va hb, rfl⟩
          · cases h

private theorem translate_alt_update_spec (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {alt : Alt} (halt : alt ∈ (translate c m acc va).alts) {u : LeafUpdate}
    (hu : alt.update = some u) :
    u.addr % 8 = 0 ∧ u.old = readDesc m c.ee u.addr ∧
    ∀ k < 64, k ≠ 7 → k ≠ 10 → u.new.toNat.testBit k = u.old.toNat.testBit k := by
  unfold translate at halt
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hu
  · dsimp only at halt
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at halt
    rcases res with ⟨reads, w⟩
    cases w with
    | error e =>
      simp only [List.mem_singleton] at halt; subst halt; cases hu
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have hspec := walkFrom_ok_spec c m va 4 c.startLevel c.tableBase0 {} level a d tp
        (tableBase0_mod8 c) (by rw [hw])
      have hlu : ∃ af db, leafUpdate a d af db = some u := by
        have hfl : ∀ k, alt ∈
            ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap
            fun af => (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
              [false, true] else [false]).map fun db =>
              { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) →
            ∃ af db, leafUpdate a d af db = some u := by
          intro k hm
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨af, _, db, _, heq⟩ := hm
          subst heq; exact ⟨af, db, hu⟩
        dsimp only at halt
        by_cases h1 : (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left h1] at halt; exact hfl .alignment halt
        · rw [ite_eq_right h1] at halt
          by_cases h2 :
              (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms tp d.toNat).x) = true
          · rw [ite_eq_left h2] at halt
            rcases List.mem_append.mp halt with hm | hm
            · exact hfl .permission hm
            · cases List.mem_singleton.mp hm; exact ⟨_, _, hu⟩
          · rw [ite_eq_right h2] at halt
            by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d.toNat).x
                else acc.read && !(c.el0Perms tp d.toNat).r ||
                  acc.write && !(c.el0Perms tp d.toNat).w) = true)
            · rw [ite_eq_left h3] at halt; exact hfl .permission halt
            · rw [ite_eq_right h3] at halt
              cases List.mem_singleton.mp halt; exact ⟨_, _, hu⟩
      obtain ⟨af, db, hleaf⟩ := hlu
      obtain ⟨ha, hd, hbits⟩ := leafUpdate_preserves_bits hleaf
      subst ha; subst hd
      exact ⟨hspec.1, hspec.2, hbits⟩

/-! ## Walk-read invariance under AF/DBM `applyUpdate` -/

private theorem walkLeaf_fst_nil (c : Cfg) (level base : Nat) (va : BitVec 64) (t : TablePerms)
    (d : BitVec 64) :
    ((if (d.toNat.testBit 1 || c.blockOK level) = true then
      if (c.contiguous level d.toNat &&
          decide (granuleBits c.tgx + stride c.tgx * (3 - level) +
            contiguousLog c.tgx level > c.iaBits) && c.contigFault) = true then
        (([] : List Nat), Except.error (FaultKind.translation, level))
      else if (decide (level < 3) && d.toNat.testBit 16 && c.nTFault) = true then
        ([], Except.error (FaultKind.translation, level))
      else if c.oaOutOfRange (c.outputAddr level (c.leafBase level d.toNat) d.toNat va) = true then
        ([], Except.error (FaultKind.addressSize, level))
      else if (!d.toNat.testBit 10 && !c.ha) = true then
        ([], Except.error (FaultKind.accessFlag, level))
      else ([], Except.ok (level, c.descAddr level base va, d, t))
    else ([], Except.error (FaultKind.translation, level))) :
      List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)).1 = [] := by
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl
  · rfl

private theorem walkFrom_reads_eq_of_bits (c : Cfg) (m m' : PhysMem) (va : BitVec 64)
    (hbits : ∀ a, a % 8 = 0 →
      ∀ k < 64, k ≠ 7 → k ≠ 10 → (readDesc m' c.ee a).toNat.testBit k =
        (readDesc m c.ee a).toNat.testBit k) :
    ∀ fuel level base t1 t2, base % 8 = 0 →
      (c.walkFrom m' va fuel level base t1).1 = (c.walkFrom m va fuel level base t2).1
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, level, base, t1, t2, hb => by
    unfold Cfg.walkFrom
    dsimp only
    split
    · rfl
    · have ha : c.descAddr level base va % 8 = 0 := descAddr_mod8 c level base va hb
      have hb0 := hbits _ ha 0 (by decide) (by decide) (by decide)
      have hb1 := hbits _ ha 1 (by decide) (by decide) (by decide)
      have hnt := nextTable_eq_of_bits c (hbits _ ha)
      generalize readDesc m' c.ee (c.descAddr level base va) = d1 at hb0 hb1 hnt ⊢
      generalize readDesc m c.ee (c.descAddr level base va) = d2 at hb0 hb1 hnt ⊢
      apply congrArg (List.cons (c.descAddr level base va))
      by_cases h0 : (!d2.toNat.testBit 0) = true
      · rw [ite_eq_left (by rw [hb0]; exact h0), ite_eq_left h0]
      · rw [ite_eq_right (by rw [hb0]; exact h0), ite_eq_right h0]
        by_cases h1 : (d2.toNat.testBit 1 && level != 3) = true
        · rw [ite_eq_left (by rw [hb1]; exact h1), ite_eq_left h1, hnt]
          exact walkFrom_reads_eq_of_bits c m m' va hbits fuel (level + 1)
            (c.nextTable d2.toNat) _ _ (nextTable_mod8 c _)
        · rw [ite_eq_right (by rw [hb1]; exact h1), ite_eq_right h1]
          exact (walkLeaf_fst_nil c level base va t1 d1).trans
            (walkLeaf_fst_nil c level base va t2 d2).symm

/-- `cfgAt` depends only on `translationControlLocs`, so changing `mem` alone leaves `cfgAt`
unchanged. -/
theorem cfgAt_with_mem (s : State) (m' : Std.ExtHashMap Nat (BitVec 8)) (va : BitVec 64) :
    cfgAt { s with mem := m' } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with mem := m' } va
    (fun l _ => hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl) (fun _ h => nomatch h)
      s.regs l (List.mem_singleton_self l))

/-- Hardware AF/DBM leaf updates preserve the descriptor addresses read by every EL0 walk,
and therefore preserve `TablesPublic pubMem` (unconditional given uniform walk endianness `hee`:
all EL0 walks in `s` share
the walk endianness `c₀.ee`). -/
theorem tablesPublic_applyUpdate {pubMem : Nat → Prop} {s : State} {va₀ : BitVec 64} {c₀ : Cfg}
    {acc₀ : Access} {alt : Alt} (halt : alt ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    (hee : ∀ va c, cfgAt s va = some c → c.ee = c₀.ee)
    (ht : TablesPublic pubMem s) :
    TablesPublic pubMem { s with mem := applyUpdate c₀.ee s.mem alt.update } := by
  cases hu : alt.update with
  | none =>
    simpa [applyUpdate] using ht
  | some u =>
    obtain ⟨hu8, huold, hubits⟩ := translate_alt_update_spec c₀ (memOf s) acc₀ va₀ halt hu
    intro va c acc hc a ha i hi
    have hc' : cfgAt s va = some c := (cfgAt_with_mem s _ va).symm.trans hc
    have hce : c.ee = c₀.ee := hee va c hc'
    have hreads : (translate c (memOf { s with mem := applyUpdate c₀.ee s.mem (some u) }) acc
        va).reads = (translate c (memOf s) acc va).reads := by
      unfold translate
      split
      · rfl
      · dsimp only
        have hstep := walkFrom_reads_eq_of_bits c (memOf s)
          (memOf { s with mem := applyUpdate c₀.ee s.mem (some u) }) va (fun addr haddr k hk h7
            h10 => by
            by_cases heq : addr = u.addr
            · subst heq
              rw [hce, testBit_readDesc_applyUpdate_hit, hubits k hk h7 h10, huold]
            · have hsame : readDesc (memOf { s with mem := applyUpdate c₀.ee s.mem (some u) })
                  c.ee addr = readDesc (memOf s) c.ee addr := by
                unfold readDesc
                have hbyte : ∀ j < 8,
                    memOf { s with mem := applyUpdate c₀.ee s.mem (some u) } (addr + j) =
                    memOf s (addr + j) := fun j hj =>
                  applyUpdate_memOf_ne (fun l hl heq' => by
                    have : addr % 8 = 0 := haddr
                    have : u.addr % 8 = 0 := hu8
                    omega)
                have h0 : memOf { s with mem := applyUpdate c₀.ee s.mem (some u) } addr =
                    memOf s addr := by simpa only [Nat.add_zero] using hbyte 0 (by omega)
                simp [List.range, List.range.loop, h0, hbyte]
              rw [hsame])
          4 c.startLevel c.tableBase0 {} {} (tableBase0_mod8 c)
        cases h1 : c.walkFrom (memOf { s with mem := applyUpdate c₀.ee s.mem (some u) }) va 4
            c.startLevel c.tableBase0 {} with
        | mk r1 w1 =>
          cases h2 : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with
          | mk r2 w2 =>
            rw [h1, h2] at hstep
            cases w1 <;> cases w2 <;> exact hstep
    rw [hreads] at ha
    exact ht va c acc hc' a ha i hi

end IsaWitness.Release.TwoRun
