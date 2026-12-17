/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProofY
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Arch.Export.C3

/-!
# `Release.TwoRun.PairReadScopeAF`: `PairReadScope` survives a read walk's access-flag update

`pairReadScope_applyUpdate`: the LDP read's domain predicate `PairReadScope va n tag` at `s` (one
16-byte quantity, `inQuantity16 va n`) holds after the leaf update of any alternative of a READ
walk at `s` (`acc₀.write = false`), when all of `s`'s configurations share the walk endianness and
the `HA` setting. Such an update sets only bit 10 (AF) of one 8-byte-aligned descriptor
(`leafUpdate a d af false`; the dirty-state path needs a write). Bit 10 feeds no descriptor field a
walk or an outcome reads: valid and table bits, next-table address, contiguous bit, nT, output
address, attributes, permissions, nG, GP. With `HA` on (an update only happens with `HA` on)
the AF check never faults. So every walk reads the same addresses and reaches the same leaf up to
bit 10, and every normal outcome is unchanged; only the alternatives' updates may differ. Backing
after the update follows from backing before (`applyUpdate` only inserts).

The byte-level `readDesc` lemmas and `walkFrom_ok_spec` are restated from `TablesPres`, where they
are private (same proofs). This is the `hYup` of `ldp_decodeExecute_spairY` for a `Y` that pins
the data VA's read scope; it is HA-uniform, not HA-off: Linux runs with `TCR.HA = 1`.
-/

public section
namespace IsaWitness.Release.TwoRun.PairReadScopeAF
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-! ## Restated from `TablesPres` (private there) -/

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


/-! ## Bit-10 invariance of the descriptor functions -/

/-- `x` and `y` agree on every bit but 10 (AF). -/
@[expose] def Bits10 (x y : Nat) : Prop := ∀ k, k ≠ 10 → x.testBit k = y.testBit k

theorem field_eq10 {x y : Nat} (h : Bits10 x y) {hi lo : Nat} (h10 : 10 < lo ∨ hi < 10) :
    field x hi lo = field y hi lo := by
  by_cases hle : lo ≤ hi
  · exact field_eq_of_testBit hle fun k h1 h2 => h k (by omega)
  · unfold field
    have : hi + 1 - lo = 0 := by omega
    rw [this, Nat.pow_zero, Nat.mod_one, Nat.mod_one]

theorem nextTable_eq10 (c : Cfg) {x y : Nat} (h : Bits10 x y) :
    c.nextTable x = c.nextTable y := by
  unfold Cfg.nextTable
  dsimp only
  have hg : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  rw [field_eq10 h (by omega : 10 < granuleBits c.tgx ∨ 47 < 10),
    field_eq10 h (by omega : 10 < 12 ∨ 15 < 10)]

theorem leafBase_eq10 (c : Cfg) (level : Nat) {x y : Nat} (h : Bits10 x y) :
    c.leafBase level x = c.leafBase level y := by
  unfold Cfg.leafBase
  dsimp only
  have hg : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  rw [field_eq10 h (by omega : 10 < granuleBits c.tgx + stride c.tgx * (3 - level) ∨ 47 < 10),
    field_eq10 h (by omega : 10 < 12 ∨ 15 < 10)]

theorem contiguous_eq10 (c : Cfg) (level : Nat) {x y : Nat} (h : Bits10 x y) :
    c.contiguous level x = c.contiguous level y := by
  unfold Cfg.contiguous; rw [h 52 (by decide)]

theorem outputAddr_eq10 (c : Cfg) (level : Nat) (va : BitVec 64) {x y : Nat} (h : Bits10 x y) :
    c.outputAddr level (c.leafBase level x) x va =
      c.outputAddr level (c.leafBase level y) y va := by
  unfold Cfg.outputAddr
  dsimp only
  rw [leafBase_eq10 c level h, contiguous_eq10 c level h]

theorem add_eq10 (t : TablePerms) {x y : Nat} (h : Bits10 x y) : t.add x = t.add y := by
  unfold TablePerms.add
  rw [field_eq10 h (by omega : 10 < 61 ∨ 62 < 10), h 60 (by decide), h 59 (by decide)]

theorem attrs_eq10 (c : Cfg) (acc : Access) {x y : Nat} (h : Bits10 x y) :
    c.attrs acc x = c.attrs acc y := by
  unfold Cfg.attrs
  dsimp only
  rw [field_eq10 h (by omega : 10 < 2 ∨ 4 < 10), field_eq10 h (by omega : 10 < 8 ∨ 9 < 10)]

theorem el0Perms_eq10 (c : Cfg) (t : TablePerms) {x y : Nat} (h : Bits10 x y) :
    c.el0Perms t x = c.el0Perms t y := by
  unfold Cfg.el0Perms Cfg.dbmWritable
  dsimp only
  rw [field_eq10 h (by omega : 10 < 6 ∨ 7 < 10), h 51 (by decide), h 54 (by decide)]

/-! ## The walk under bit-10 changes -/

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

theorem walkFrom_reads_eq10 (c : Cfg) (m m' : PhysMem) (va : BitVec 64)
    (hbits : ∀ a, a % 8 = 0 → Bits10 (readDesc m' c.ee a).toNat (readDesc m c.ee a).toNat) :
    ∀ fuel level base t1 t2, base % 8 = 0 →
      (c.walkFrom m' va fuel level base t1).1 = (c.walkFrom m va fuel level base t2).1
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, level, base, t1, t2, hb => by
    unfold Cfg.walkFrom
    dsimp only
    split
    · rfl
    · have ha : c.descAddr level base va % 8 = 0 := descAddr_mod8 c level base va hb
      have hB := hbits _ ha
      have hb0 := hB 0 (by decide)
      have hb1 := hB 1 (by decide)
      have hnt := nextTable_eq10 c hB
      generalize readDesc m' c.ee (c.descAddr level base va) = d1 at hb0 hb1 hnt ⊢
      generalize readDesc m c.ee (c.descAddr level base va) = d2 at hb0 hb1 hnt ⊢
      apply congrArg (List.cons (c.descAddr level base va))
      by_cases h0 : (!d2.toNat.testBit 0) = true
      · rw [ite_eq_left (by rw [hb0]; exact h0), ite_eq_left h0]
      · rw [ite_eq_right (by rw [hb0]; exact h0), ite_eq_right h0]
        by_cases h1 : (d2.toNat.testBit 1 && level != 3) = true
        · rw [ite_eq_left (by rw [hb1]; exact h1), ite_eq_left h1, hnt]
          exact walkFrom_reads_eq10 c m m' va hbits fuel (level + 1)
            (c.nextTable d2.toNat) _ _ (nextTable_mod8 c _)
        · rw [ite_eq_right (by rw [hb1]; exact h1), ite_eq_right h1]
          exact (walkLeaf_fst_nil c level base va t1 d1).trans
            (walkLeaf_fst_nil c level base va t2 d2).symm

theorem translate_reads_eq10 (c : Cfg) (m m' : PhysMem) (acc : Access) (va : BitVec 64)
    (hbits : ∀ a, a % 8 = 0 → Bits10 (readDesc m' c.ee a).toNat (readDesc m c.ee a).toNat) :
    (translate c m' acc va).reads = (translate c m acc va).reads := by
  unfold translate
  split
  · rfl
  · dsimp only
    have hstep := walkFrom_reads_eq10 c m m' va hbits 4 c.startLevel c.tableBase0 {} {}
      (tableBase0_mod8 c)
    cases h1 : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} with
    | mk r1 w1 =>
      cases h2 : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      | mk r2 w2 =>
        rw [h1, h2] at hstep
        cases w1 <;> cases w2 <;> exact hstep

/-- With `HA` on, a walk that reaches a leaf through descriptors changed only in bit 10 reaches
the same leaf (level, address, table controls) through the original descriptors. -/
theorem walkFrom_ok_eq10 (c : Cfg) (m m' : PhysMem) (va : BitVec 64) (hha : c.ha = true)
    (hbits : ∀ a, a % 8 = 0 → Bits10 (readDesc m' c.ee a).toNat (readDesc m c.ee a).toNat) :
    ∀ fuel level base t l a d' tp, base % 8 = 0 →
      (c.walkFrom m' va fuel level base t).2 = .ok (l, a, d', tp) →
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, readDesc m c.ee a, tp)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, l, a, d', tp, hb, h => by
    unfold Cfg.walkFrom at h ⊢
    dsimp only at h ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · rw [ite_eq_left hoa] at h; cases h
    rw [ite_eq_right hoa] at h ⊢
    have hB := hbits _ (descAddr_mod8 c level base va hb)
    generalize readDesc m' c.ee (c.descAddr level base va) = d1 at h hB
    simp only [hB 0 (by decide), hB 1 (by decide), hB 16 (by decide),
      contiguous_eq10 c level hB, outputAddr_eq10 c level va hB, nextTable_eq10 c hB,
      add_eq10 t hB, hha, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · cases h
    rename_i hc0; rw [ite_eq_right hc0]
    split at h
    · rename_i hc1; rw [ite_eq_left hc1]
      exact walkFrom_ok_eq10 c m m' va hha hbits fuel _ _ _ l a d' tp (nextTable_mod8 c _) h
    rename_i hc1; rw [ite_eq_right hc1]
    split at h
    · rename_i hc2; rw [ite_eq_left hc2]
      split at h
      · cases h
      rename_i hc3; rw [ite_eq_right hc3]
      split at h
      · cases h
      rename_i hc4; rw [ite_eq_right hc4]
      split at h
      · cases h
      rename_i hc5; rw [ite_eq_right hc5]
      cases h
      rfl
    · cases h

/-- With `HA` on and descriptors changed only in bit 10, every normal outcome of a translation is a
normal outcome of the original translation, and both come with the leaf update of the same leaf
address. -/
theorem translate_ok_eq10 (c : Cfg) (m m' : PhysMem) (acc : Access) (va : BitVec 64)
    (hha : c.ha = true)
    (hbits : ∀ a, a % 8 = 0 → Bits10 (readDesc m' c.ee a).toNat (readDesc m c.ee a).toNat)
    {alt' : Alt} (halt : alt' ∈ (translate c m' acc va).alts)
    {pa : Nat} {at' : Attrs} {g p : Bool} (hok : alt'.outcome = .ok pa at' g p) :
    ∃ alt ∈ (translate c m acc va).alts, alt.outcome = .ok pa at' g p ∧ ∃ a, a % 8 = 0 ∧
      alt'.update = leafUpdate a (readDesc m' c.ee a) c.ha
        (c.dbmWritable (readDesc m' c.ee a).toNat && acc.write) ∧
      alt.update = leafUpdate a (readDesc m c.ee a) c.ha
        (c.dbmWritable (readDesc m c.ee a).toNat && acc.write) := by
  unfold translate at halt ⊢
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hok
  rename_i hc; rw [ite_eq_right hc]
  dsimp only at halt ⊢
  generalize hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = res' at halt
  rcases res' with ⟨reads', w'⟩
  cases w' with
  | error e => simp only [List.mem_singleton] at halt; subst halt; cases hok
  | ok leaf =>
    rcases leaf with ⟨level, a, d', tp⟩
    obtain ⟨ha8, hd'⟩ := walkFrom_ok_spec c m' va 4 _ _ {} level a d' tp (tableBase0_mod8 c)
      (by rw [hw'])
    have hm := walkFrom_ok_eq10 c m m' va hha hbits 4 _ _ {} level a d' tp (tableBase0_mod8 c)
      (by rw [hw'])
    subst hd'
    have hB := hbits a ha8
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at hm
    rcases res with ⟨reads, w⟩
    dsimp only at hm
    subst hm
    dsimp only at halt ⊢
    rw [attrs_eq10 c acc hB, el0Perms_eq10 c tp hB, outputAddr_eq10 c level va hB,
      hB 11 (by decide), hB 50 (by decide)] at halt
    have hfa : ∀ k (l : List Bool) (f : Bool → List Alt), alt' ∈ l.flatMap f →
        (∀ af, ∀ x ∈ f af, x.outcome = .fault k level) → False := by
      intro k l f hm hf
      obtain ⟨af, _, hx⟩ := List.mem_flatMap.mp hm
      rw [hf af _ hx] at hok; cases hok
    have hfl : ∀ k, alt' ∈
        ((if c.ha && !(readDesc m' c.ee a).toNat.testBit 10 then [false, true] else [false]).flatMap
        fun af => (if k == FaultKind.alignment &&
            (c.dbmWritable (readDesc m' c.ee a).toNat && acc.write) then
          [false, true] else [false]).map fun db =>
          { outcome := Outcome.fault k level,
            update := leafUpdate a (readDesc m' c.ee a) af db : Alt }) → False := by
      intro k hm
      refine hfa k _ _ hm fun af x hx => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    by_cases h1 : (!acc.fetch && (c.attrs acc (readDesc m c.ee a).toNat).device &&
        !acc.aligned) = true
    · rw [ite_eq_left h1] at halt; exact (hfl _ halt).elim
    rw [ite_eq_right h1] at halt ⊢
    by_cases h2 : (acc.fetch && (c.attrs acc (readDesc m c.ee a).toNat).device &&
        (c.el0Perms tp (readDesc m c.ee a).toNat).x) = true
    · rw [ite_eq_left h2] at halt ⊢
      rcases List.mem_append.mp halt with hm | hm
      · exact (hfl _ hm).elim
      · rw [List.mem_singleton] at hm; subst hm
        exact ⟨_, List.mem_append.mpr (.inr (List.mem_singleton_self _)), hok, a, ha8, rfl, rfl⟩
    rw [ite_eq_right h2] at halt ⊢
    by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp (readDesc m c.ee a).toNat).x
        else acc.read && !(c.el0Perms tp (readDesc m c.ee a).toNat).r ||
          acc.write && !(c.el0Perms tp (readDesc m c.ee a).toNat).w) = true)
    · rw [ite_eq_left h3] at halt; exact (hfl _ halt).elim
    rw [ite_eq_right h3] at halt ⊢
    rw [List.mem_singleton] at halt; subst halt
    exact ⟨_, List.mem_singleton_self _, hok, a, ha8, rfl, rfl⟩

/-! ## The leaf update of a read walk -/

theorem leafUpdate_addr {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (hu : leafUpdate a d af db = some u) : u.addr = a := by
  unfold leafUpdate at hu
  dsimp only at hu
  let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
  let n2 : BitVec 64 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
  have hu' : (if (n2 != d) = true then some { addr := a, old := d, new := n2 } else none) =
      some u := hu
  by_cases hne : (n2 != d) = true
  · simp only [hne, ↓reduceIte, Option.some.injEq] at hu'
    subst hu'; rfl
  · simp only [hne] at hu'
    cases hu'

theorem leafUpdate_read_spec {a : Nat} {d : BitVec 64} {af : Bool} {u : LeafUpdate}
    (hu : leafUpdate a d af false = some u) :
    af = true ∧ u.addr = a ∧ u.old = d ∧ Bits10 u.new.toNat d.toNat := by
  unfold leafUpdate at hu
  dsimp only at hu
  let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
  have hu' : (if (n1 != d) = true then some { addr := a, old := d, new := n1 } else none) =
      some u := hu
  by_cases hne : (n1 != d) = true
  · simp only [hne, ↓reduceIte, Option.some.injEq] at hu'
    subst hu'
    cases af
    · simp [n1] at hne
    · refine ⟨rfl, rfl, rfl, fun k hk => ?_⟩
      have h1024 : Nat.testBit 1024 k = false := by
        rw [show (1024 : Nat) = 2 ^ 10 from rfl, Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm hk)
      simp [n1, BitVec.toNat_or, Nat.testBit_or, h1024]
  · simp only [hne] at hu'
    cases hu'

/-- The leaf update of any alternative of a READ walk sets only the access flag of one 8-byte
aligned descriptor, and only when `HA` is on. -/
theorem translate_read_update_spec (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (hw : acc.write = false) {alt : Alt} (halt : alt ∈ (translate c m acc va).alts)
    {u : LeafUpdate} (hu : alt.update = some u) :
    u.addr % 8 = 0 ∧ u.old = readDesc m c.ee u.addr ∧ c.ha = true ∧ Bits10 u.new.toNat u.old.toNat
    := by
  unfold translate at halt
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hu
  · dsimp only at halt
    generalize hwk : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at halt
    rcases res with ⟨reads, w⟩
    cases w with
    | error e =>
      simp only [List.mem_singleton] at halt; subst halt; cases hu
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have hspec := walkFrom_ok_spec c m va 4 c.startLevel c.tableBase0 {} level a d tp
        (tableBase0_mod8 c) (by rw [hwk])
      have hlu : ∃ af, (af = true → c.ha = true) ∧ leafUpdate a d af false = some u := by
        have hfl : ∀ k, alt ∈
            ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap
            fun af => (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
              [false, true] else [false]).map fun db =>
              { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) →
            ∃ af, (af = true → c.ha = true) ∧ leafUpdate a d af false = some u := by
          intro k hm
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨af, haf, db, hdb, heq⟩ := hm
          subst heq
          rw [hw, Bool.and_false, Bool.and_false] at hdb
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hdb
          subst hdb
          refine ⟨af, fun ht => ?_, hu⟩
          subst ht
          split at haf
          · rename_i hc; exact (Bool.and_eq_true _ _ ▸ hc).1
          · simp at haf
        have hok : alt.update = leafUpdate a d c.ha (c.dbmWritable d.toNat && acc.write) →
            ∃ af, (af = true → c.ha = true) ∧ leafUpdate a d af false = some u := by
          intro he
          rw [hw, Bool.and_false] at he
          exact ⟨c.ha, id, he ▸ hu⟩
        dsimp only at halt
        by_cases h1 : (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left h1] at halt; exact hfl .alignment halt
        · rw [ite_eq_right h1] at halt
          by_cases h2 :
              (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms tp d.toNat).x) = true
          · rw [ite_eq_left h2] at halt
            rcases List.mem_append.mp halt with hm | hm
            · exact hfl .permission hm
            · rw [List.mem_singleton] at hm; subst hm; exact hok rfl
          · rw [ite_eq_right h2] at halt
            by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d.toNat).x
                else acc.read && !(c.el0Perms tp d.toNat).r ||
                  acc.write && !(c.el0Perms tp d.toNat).w) = true)
            · rw [ite_eq_left h3] at halt; exact hfl .permission halt
            · rw [ite_eq_right h3] at halt
              rw [List.mem_singleton] at halt; subst halt; exact hok rfl
      obtain ⟨af, haf, hleaf⟩ := hlu
      obtain ⟨hat, ha, hd, hbits⟩ := leafUpdate_read_spec hleaf
      subst ha; subst hd
      exact ⟨hspec.1, hspec.2, haf hat, hbits⟩

/-! ## Keys of `applyUpdate` -/

theorem foldl_insert_isSome (f : Nat → Nat) (v : Nat → BitVec 8) (x : Nat) :
    ∀ (xs : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)),
      ((xs.foldl (fun m i => m.insert (f i) (v i)) m).get? x).isSome = true ↔
        (m.get? x).isSome = true ∨ ∃ i ∈ xs, f i = x
  | [], m => by simp
  | b :: xs, m => by
    rw [List.foldl_cons, foldl_insert_isSome f v x xs]
    by_cases h : f b = x
    · subst h; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h]

theorem isSome_applyUpdate_iff (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : LeafUpdate)
    (x : Nat) :
    ((applyUpdate ee m (some u)).get? x).isSome = true ↔
      (m.get? x).isSome = true ∨ (u.addr ≤ x ∧ x < u.addr + 8) := by
  unfold applyUpdate
  rw [foldl_insert_isSome (fun i => u.addr + i)
    (fun i => BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i)))) x]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact .inl h
    · exact .inr ⟨by omega, by have := List.mem_range.mp hi; omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨x - u.addr, List.mem_range.mpr (by omega), by omega⟩

theorem isSome_applyUpdate_mono (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) {x : Nat} (h : (m.get? x).isSome = true) :
    ((applyUpdate ee m u).get? x).isSome = true := by
  cases u with
  | none => exact h
  | some u => exact (isSome_applyUpdate_iff ee m u x).mpr (.inl h)

theorem readDesc_applyUpdate_ne {ee ee' : Bool} {s : State} {u : LeafUpdate} {a : Nat}
    (ha : a % 8 = 0) (hu8 : u.addr % 8 = 0) (hne : a ≠ u.addr) :
    readDesc (memOf { s with mem := applyUpdate ee s.mem (some u) }) ee' a =
      readDesc (memOf s) ee' a := by
  unfold readDesc
  have hbyte : ∀ j < 8, memOf { s with mem := applyUpdate ee s.mem (some u) } (a + j) =
      memOf s (a + j) := fun j hj =>
    applyUpdate_memOf_ne (fun l hl heq' => by omega)
  have h0 : memOf { s with mem := applyUpdate ee s.mem (some u) } a = memOf s a := by
    simpa only [Nat.add_zero] using hbyte 0 (by omega)
  simp [List.range, List.range.loop, h0, hbyte]

/-! ## `PairReadScope` after a read walk's update -/

/-- **`pairReadScope_applyUpdate`.** `PairReadScope va n tag` (one 16-byte quantity) survives the
leaf update of any alternative of an EL0 READ translation at `s`. -/
theorem pairReadScope_applyUpdate
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {s : State} {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt₀ : Alt}
    (hc₀ : cfgAt s va₀ = some c₀) (hw₀ : acc₀.write = false)
    (halt₀ : alt₀ ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    {va : BitVec 64} {n : Nat} {tag : Bool} (hq : inQuantity16 va n)
    (h : PairReadScope va n tag s) :
    PairReadScope va n tag { s with mem := applyUpdate c₀.ee s.mem alt₀.update } := by
  cases hu₀ : alt₀.update with
  | none => simpa only [applyUpdate] using h
  | some u₀ =>
    obtain ⟨hal, hall⟩ := h
    refine ⟨hal, fun D r hr => ⟨fun _ => ?_, fun hn => absurd hq hn⟩⟩
    obtain ⟨c, hsc, hback⟩ := (hall D r hr).1 hq
    obtain ⟨hA8, hold, hha0, hbits0⟩ :=
      translate_read_update_spec c₀ (memOf s) acc₀ va₀ hw₀ halt₀ hu₀
    have hshared := IsaWitness.Export.C3.cfgAtSharedWalkControls s va va₀ c c₀ hsc.cfg hc₀
    have hce : c.ee = c₀.ee := hshared.2.1
    have hcha : c.ha = true := hshared.2.2.1.trans hha0
    have hbits : ∀ a, a % 8 = 0 →
        Bits10 (readDesc (memOf { s with mem := applyUpdate c₀.ee s.mem (some u₀) }) c.ee a).toNat
          (readDesc (memOf s) c.ee a).toNat := by
      intro a ha k hk
      by_cases heq : a = u₀.addr
      · subst heq
        rw [hce, testBit_readDesc_applyUpdate_hit, hbits0 k hk, hold]
      · rw [readDesc_applyUpdate_ne ha hA8 heq]
    refine ⟨c, hSP.inScope_transport hsc rfl (translate_reads_eq10 c _ _ _ va hbits)
      (fun x hx => isSome_applyUpdate_mono _ _ _ hx), ?_⟩
    intro alt' halt' pa at' g p hok
    obtain ⟨alt, halt, hok', a, ha8, hu', hu⟩ :=
      translate_ok_eq10 c (memOf s) _ _ va hcha hbits halt' hok
    obtain ⟨h1, h2, h3⟩ := hback alt halt pa at' g p hok'
    refine ⟨h1, h2, fun i hi => ?_⟩
    have hx := h3 i hi
    cases hua : alt.update with
    | none =>
      rw [hua] at hx
      exact isSome_applyUpdate_mono _ _ _ (isSome_applyUpdate_mono _ _ _ hx)
    | some u =>
      rw [hua] at hx
      rcases (isSome_applyUpdate_iff _ _ _ _).mp hx with hm | ⟨hlo, hhi⟩
      · exact isSome_applyUpdate_mono _ _ _ (isSome_applyUpdate_mono _ _ _ hm)
      · have hau : u.addr = a := leafUpdate_addr (hu ▸ hua)
        by_cases hA : a = u₀.addr
        · exact isSome_applyUpdate_mono _ _ _
            ((isSome_applyUpdate_iff _ _ _ _).mpr (.inr ⟨by omega, by omega⟩))
        · have hd := readDesc_applyUpdate_ne (ee := c₀.ee) (ee' := c.ee) (s := s) ha8 hA8 hA
          have hup : alt'.update = some u := by rw [hu', hd, ← hu, hua]
          rw [hup]
          exact (isSome_applyUpdate_iff _ _ _ _).mpr (.inr ⟨hlo, hhi⟩)

end IsaWitness.Release.TwoRun.PairReadScopeAF
