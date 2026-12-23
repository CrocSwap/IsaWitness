/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairReadScopeAFDefs
public import IsaWitness.Release.TwoRun.MemReadPProofY
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Arch.Export.C3

/-!
# `Release.TwoRun.PairReadScopeAF`: the LDP read scope survives a read walk's access-flag update

`pairReadScope_applyUpdate`: the LDP read's domain predicate `PairAlignedInScopeAtP va n tag`
(`MemReadProofP`; one 16-byte quantity or two halves) at `s` holds after the leaf update of any
alternative of a READ walk at `s` (`acc₀.write = false`).

A read walk's update is `none`, or, with `HA = 1`, the access-flag update of one 8-byte-aligned
descriptor as it reads now (`translate_read_update_spec`; the dirty-state path needs a write).
With `HA = 1` an AF-clear leaf already gives `.ok` (the hardware sets AF instead of faulting), so
setting AF changes no normal outcome. With `HA = 0` there is no update at all. `HA` and the walk
endianness are the same for every configuration of a state (`cfgAtSharedWalkControls`: one
`TCR_ELx` for both halves of the deployment's VHE regime).

Bit 10 (AF) feeds no descriptor field a walk or an outcome reads: valid and table bits,
next-table address, contiguous bit, nT, output address, attributes, permissions, nG, GP
(`*_eq10`). `AFStep ee s t` relates states with the same registers, descriptors equal up to
bit 10 (AF never cleared), every present byte kept, and every changed descriptor fully present.
`translate_corr`: along such a step every alternative of the later translation has one of the
earlier translation with the same normal outcome, and their updates keep the step. So in-scope
translations with backed normal outcomes carry over (`scope_transfer`), for the first half and,
after either half's update, for the second (`pairReadScope_of_afStep`).

The byte-level `readDesc` lemmas, `walkFrom_ok_spec` and the reads-invariance of the walk are
restated from `TablesPres`, where they are private (TODO dedupe with TablesPres). This is the
`hYup` of `ldp_decodeExecute_spairY` for a `Y` that pins the data VA's read scope.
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

/-- The leaf update of any alternative of a READ walk is the access-flag update of one 8-byte
aligned descriptor as it reads now, and happens only when `HA` is on. -/
theorem translate_read_update_spec (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (hw : acc.write = false) {alt : Alt} (halt : alt ∈ (translate c m acc va).alts)
    {u : LeafUpdate} (hu : alt.update = some u) :
    ∃ a, a % 8 = 0 ∧ c.ha = true ∧ alt.update = leafUpdate a (readDesc m c.ee a) true false := by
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
      obtain ⟨hat, -, -, -⟩ := leafUpdate_read_spec hleaf
      subst hat
      refine ⟨a, hspec.1, haf rfl, ?_⟩
      rw [hu, ← hleaf, hspec.2]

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

/-! ## Access-flag steps -/

theorem testBit_orAF (d : BitVec 64) (k : Nat) :
    (d ||| 1#64 <<< 10).toNat.testBit k = (d.toNat.testBit k || decide (k = 10)) := by
  have h : (1#64 <<< 10 : BitVec 64).toNat = 2 ^ 10 := by decide
  rw [BitVec.toNat_or, Nat.testBit_or, h, Nat.testBit_two_pow]
  by_cases hk : k = 10
  · subst hk; simp
  · simp [hk, Ne.symm hk]

theorem bv_eq_of_bits10 {x y : BitVec 64} (h : Bits10 x.toNat y.toNat)
    (h10 : x.toNat.testBit 10 = y.toNat.testBit 10) : x = y := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k = 10
  · subst hk; exact h10
  · exact h k hk

theorem leafUpdate_af_cases (a : Nat) (d : BitVec 64) :
    (leafUpdate a d true false = none ∧ d.toNat.testBit 10 = true) ∨
    (leafUpdate a d true false = some { addr := a, old := d, new := d ||| 1#64 <<< 10 } ∧
      d.toNat.testBit 10 = false) := by
  have hdef : leafUpdate a d true false =
      if ((d ||| 1#64 <<< 10) != d) = true then
        some { addr := a, old := d, new := d ||| 1#64 <<< 10 } else none := rfl
  rw [hdef]
  by_cases h10 : d.toNat.testBit 10 = true
  · left
    have heq : (d ||| 1#64 <<< 10) = d :=
      bv_eq_of_bits10 (fun k hk => by rw [testBit_orAF]; simp [hk]) (by rw [testBit_orAF, h10]; rfl)
    rw [heq, ite_eq_right (by simp)]
    exact ⟨rfl, h10⟩
  · right
    have hne : (d ||| 1#64 <<< 10) ≠ d := fun he => by
      have := congrArg (fun x : BitVec 64 => x.toNat.testBit 10) he
      simp only [testBit_orAF] at this
      simp at this
      exact h10 this
    have hb : ((d ||| 1#64 <<< 10) != d) = true := bne_iff_ne.mpr hne
    rw [ite_eq_left hb]
    exact ⟨rfl, by simpa using h10⟩

theorem leafUpdate_noaf (a : Nat) (d : BitVec 64) : leafUpdate a d false false = none := by
  have hdef : leafUpdate a d false false =
      if (d != d) = true then some { addr := a, old := d, new := d } else none := rfl
  rw [hdef]; simp

theorem afStep_refl (ee : Bool) (s : State) : AFStep ee s s :=
  ⟨rfl, fun _ _ => ⟨fun _ _ => rfl, id⟩, fun _ h => h, fun _ _ => .inl rfl⟩

/-- The access-flag update of the descriptor at `a`, as `s` reads it. -/
theorem after_leaf (ee : Bool) (s : State) {a : Nat} (ha : a % 8 = 0) :
    readDesc (memOf { s with mem := (applyUpdate ee s.mem
        (leafUpdate a (readDesc (memOf s) ee a) true false)) }) ee a =
      readDesc (memOf s) ee a ||| 1#64 <<< 10 ∧
    (∀ b, b % 8 = 0 → b ≠ a → readDesc (memOf { s with mem := (applyUpdate ee s.mem
        (leafUpdate a (readDesc (memOf s) ee a) true false)) }) ee b =
      readDesc (memOf s) ee b) ∧
    (∀ x, ((applyUpdate ee s.mem
        (leafUpdate a (readDesc (memOf s) ee a) true false)).get? x).isSome = true ↔
      (s.mem.get? x).isSome = true ∨
        ((readDesc (memOf s) ee a).toNat.testBit 10 = false ∧ a ≤ x ∧ x < a + 8)) := by
  rcases leafUpdate_af_cases a (readDesc (memOf s) ee a) with ⟨hn, h10⟩ | ⟨hs, h10⟩
  · rw [hn]
    have heq : (readDesc (memOf s) ee a ||| 1#64 <<< 10) = readDesc (memOf s) ee a :=
      bv_eq_of_bits10 (fun k hk => by rw [testBit_orAF]; simp [hk])
        (by rw [testBit_orAF, h10]; rfl)
    refine ⟨heq.symm, fun _ _ _ => rfl, fun x => ?_⟩
    simp only [applyUpdate, h10]
    simp
  · rw [hs]
    refine ⟨testBit_readDesc_applyUpdate_hit ee s _, fun b hb hba =>
      readDesc_applyUpdate_ne hb ha hba, fun x => ?_⟩
    rw [isSome_applyUpdate_iff]
    simp only [h10, true_and]

theorem afStep_self_leaf (ee : Bool) (s : State) {a : Nat} (ha : a % 8 = 0) :
    AFStep ee s { s with mem := (applyUpdate ee s.mem
      (leafUpdate a (readDesc (memOf s) ee a) true false)) } := by
  obtain ⟨hSa, hSb, hSk⟩ := after_leaf ee s ha
  refine ⟨rfl, fun b hb => ?_, fun x hx => (hSk x).mpr (.inl hx), fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba
      rw [hSa]
      exact ⟨fun k hk => by rw [testBit_orAF]; simp [hk], fun _ => by rw [testBit_orAF]; simp⟩
    · rw [hSb b hb hba]; exact ⟨fun _ _ => rfl, id⟩
  · by_cases hba : b = a
    · subst hba
      by_cases h10 : (readDesc (memOf s) ee b).toNat.testBit 10 = false
      · exact .inr fun j hj => (hSk _).mpr (.inr ⟨h10, by omega, by omega⟩)
      · left
        rw [hSa]
        exact bv_eq_of_bits10 (fun k hk => by rw [testBit_orAF]; simp [hk])
          (by rw [testBit_orAF]; simp at h10; simp [h10])
    · exact .inl (hSb b hb hba)

/-- Matching access-flag updates of the same descriptor keep an access-flag step. -/
theorem afStep_leaf2 {ee : Bool} {s t : State} (hst : AFStep ee s t) {a : Nat} (ha : a % 8 = 0)
    (af : Bool) {db db' : Bool} (hdb : db = false) (hdb' : db' = false) :
    AFStep ee { s with mem := applyUpdate ee s.mem (leafUpdate a (readDesc (memOf s) ee a) af db) }
      { t with mem := applyUpdate ee t.mem (leafUpdate a (readDesc (memOf t) ee a) af db') } := by
  subst hdb hdb'
  cases af
  · rw [leafUpdate_noaf, leafUpdate_noaf]; exact hst
  obtain ⟨hSa, hSb, hSk⟩ := after_leaf ee s ha
  obtain ⟨hTa, hTb, hTk⟩ := after_leaf ee t ha
  refine ⟨hst.1, fun b hb => ?_, fun x hx => ?_, fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba
      rw [hSa, hTa]
      refine ⟨fun k hk => ?_, fun _ => by rw [testBit_orAF]; simp⟩
      rw [testBit_orAF, testBit_orAF, (hst.2.1 b hb).1 k hk]
    · rw [hSb b hb hba, hTb b hb hba]; exact hst.2.1 b hb
  · rcases (hSk x).mp hx with h | ⟨h10, hlo, hhi⟩
    · exact (hTk x).mpr (.inl (hst.2.2.1 x h))
    · by_cases h10' : (readDesc (memOf t) ee a).toNat.testBit 10 = false
      · exact (hTk x).mpr (.inr ⟨h10', hlo, hhi⟩)
      · have hne : readDesc (memOf t) ee a ≠ readDesc (memOf s) ee a := fun he => by
          rw [he] at h10'; exact h10' h10
        rcases hst.2.2.2 a ha with he | hk
        · exact absurd he hne
        · have := hk (x - a) (by omega)
          rw [show a + (x - a) = x by omega] at this
          exact (hTk x).mpr (.inl this)
  · by_cases hba : b = a
    · subst hba
      rw [hSa, hTa]
      rcases hst.2.2.2 b hb with he | hk
      · left; rw [he]
      · right; intro j hj; exact (hTk _).mpr (.inl (hk j hj))
    · rw [hSb b hb hba, hTb b hb hba]
      rcases hst.2.2.2 b hb with he | hk
      · exact .inl he
      · right; intro j hj; exact (hTk _).mpr (.inl (hk j hj))

/-- Writing the access-flag update that `s` selects keeps the step from `s`, even when an
earlier walk already wrote this descriptor. -/
theorem afStep_replay {ee : Bool} {s t : State} (hst : AFStep ee s t) {a : Nat} (ha : a % 8 = 0) :
    AFStep ee s { t with mem := (applyUpdate ee t.mem
      (leafUpdate a (readDesc (memOf s) ee a) true false)) } := by
  rcases leafUpdate_af_cases a (readDesc (memOf s) ee a) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hst
  rw [h]
  have hit := testBit_readDesc_applyUpdate_hit ee t
    { addr := a, old := readDesc (memOf s) ee a, new := readDesc (memOf s) ee a ||| 1#64 <<< 10 }
  refine ⟨hst.1, fun b hb => ?_, fun x hx => isSome_applyUpdate_mono ee _ _ (hst.2.2.1 x hx),
    fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba
      rw [hit]
      exact ⟨fun k hk => by rw [testBit_orAF]; simp [hk], fun _ => by rw [testBit_orAF]; simp⟩
    · rw [readDesc_applyUpdate_ne hb ha hba]; exact hst.2.1 b hb
  · by_cases hba : b = a
    · subst hba
      exact .inr fun j hj => (isSome_applyUpdate_iff ee _ _ _).mpr
        (.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩)
    · rw [readDesc_applyUpdate_ne hb ha hba]
      exact (hst.2.2.2 b hb).imp id fun h j hj => isSome_applyUpdate_mono ee _ _ (h j hj)

/-- Along an access-flag step (`HA` on, a read access), every alternative of the later
translation has one of the earlier translation with the same normal outcome, and their leaf
updates keep the step. -/
theorem translate_corr (c : Cfg) (s t : State) (acc : Access) (va : BitVec 64)
    (hha : c.ha = true) (hw : acc.write = false) (hst : AFStep c.ee s t)
    {alt' : Alt} (halt' : alt' ∈ (translate c (memOf t) acc va).alts) :
    ∃ alt ∈ (translate c (memOf s) acc va).alts,
      (∀ pa at' g p, alt'.outcome = .ok pa at' g p → alt.outcome = .ok pa at' g p) ∧
      AFStep c.ee { s with mem := applyUpdate c.ee s.mem alt.update }
        { t with mem := applyUpdate c.ee t.mem alt'.update } := by
  have hbits : ∀ a, a % 8 = 0 →
      Bits10 (readDesc (memOf t) c.ee a).toNat (readDesc (memOf s) c.ee a).toNat :=
    fun a ha => (hst.2.1 a ha).1
  have hbits' : ∀ a, a % 8 = 0 →
      Bits10 (readDesc (memOf s) c.ee a).toNat (readDesc (memOf t) c.ee a).toNat :=
    fun a ha k hk => ((hst.2.1 a ha).1 k hk).symm
  have hrefl : AFStep c.ee { s with mem := applyUpdate c.ee s.mem none }
      { t with mem := applyUpdate c.ee t.mem none } := hst
  unfold translate at halt' ⊢
  split at halt'
  · rename_i hc
    rw [ite_eq_left hc]
    simp only [List.mem_singleton] at halt'; subst halt'
    refine ⟨_, List.mem_singleton_self _, ?_, hrefl⟩
    intro _ _ _ _ h; cases h
  rename_i hc; rw [ite_eq_right hc]
  dsimp only at halt' ⊢
  generalize hwt : c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {} = res' at halt'
  rcases res' with ⟨reads', w'⟩
  generalize hws : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = res
  rcases res with ⟨reads, w⟩
  cases w' with
  | error e =>
    simp only [List.mem_singleton] at halt'; subst halt'
    cases w with
    | error e2 =>
      rcases e2 with ⟨k, l⟩
      refine ⟨_, List.mem_singleton_self _, ?_, hrefl⟩
      intro _ _ _ _ h; cases h
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have := walkFrom_ok_eq10 c (memOf t) (memOf s) va hha hbits' 4 _ _ {} level a d tp
        (tableBase0_mod8 c) (by rw [hws])
      rw [hwt] at this; cases this
  | ok leaf =>
    rcases leaf with ⟨level, a, d', tp⟩
    obtain ⟨ha8, hd'⟩ := walkFrom_ok_spec c (memOf t) va 4 _ _ {} level a d' tp
      (tableBase0_mod8 c) (by rw [hwt])
    have hm := walkFrom_ok_eq10 c (memOf s) (memOf t) va hha hbits 4 _ _ {} level a d' tp
      (tableBase0_mod8 c) (by rw [hwt])
    rw [hws] at hm
    dsimp only at hm
    subst hm hd'
    have hB := hbits a ha8
    have hmono := (hst.2.1 a ha8).2
    dsimp only at halt' ⊢
    rw [attrs_eq10 c acc hB, el0Perms_eq10 c tp hB, outputAddr_eq10 c level va hB,
      hB 11 (by decide), hB 50 (by decide)] at halt'
    have hfl : ∀ k, alt' ∈
        ((if c.ha && !(readDesc (memOf t) c.ee a).toNat.testBit 10 then [false, true]
          else [false]).flatMap
        fun af => (if k == FaultKind.alignment &&
            (c.dbmWritable (readDesc (memOf t) c.ee a).toNat && acc.write) then
          [false, true] else [false]).map fun db =>
          { outcome := Outcome.fault k level,
            update := leafUpdate a (readDesc (memOf t) c.ee a) af db : Alt }) →
        ∃ alt ∈ ((if c.ha && !(readDesc (memOf s) c.ee a).toNat.testBit 10 then [false, true]
          else [false]).flatMap
        fun af => (if k == FaultKind.alignment &&
            (c.dbmWritable (readDesc (memOf s) c.ee a).toNat && acc.write) then
          [false, true] else [false]).map fun db =>
          { outcome := Outcome.fault k level,
            update := leafUpdate a (readDesc (memOf s) c.ee a) af db : Alt }),
          (∀ pa at' g p, alt'.outcome = .ok pa at' g p → alt.outcome = .ok pa at' g p) ∧
          AFStep c.ee { s with mem := applyUpdate c.ee s.mem alt.update }
            { t with mem := applyUpdate c.ee t.mem alt'.update } := by
      intro k hm
      obtain ⟨af, haf, hx⟩ := List.mem_flatMap.mp hm
      obtain ⟨db, hdb, rfl⟩ := List.mem_map.mp hx
      rw [hw, Bool.and_false, Bool.and_false] at hdb
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hdb
      subst hdb
      refine ⟨⟨Outcome.fault k level, leafUpdate a (readDesc (memOf s) c.ee a) af false⟩,
        List.mem_flatMap.mpr ⟨af, ?_, List.mem_map.mpr ⟨false, by split <;> simp, rfl⟩⟩,
        ?_, afStep_leaf2 hst ha8 af rfl rfl⟩
      rotate_left
      · intro _ _ _ _ h; cases h
      cases af
      · split <;> simp
      · split at haf
        · rename_i hc'
          rw [Bool.and_eq_true] at hc'
          have h10 : (readDesc (memOf t) c.ee a).toNat.testBit 10 = false := by
            simpa using hc'.2
          have h10s : (readDesc (memOf s) c.ee a).toNat.testBit 10 = false := by
            cases hs : (readDesc (memOf s) c.ee a).toNat.testBit 10
            · rfl
            · rw [hmono hs] at h10; cases h10
          rw [hha, h10s]; simp
        · simp at haf
    have hok : AFStep c.ee { s with mem := (applyUpdate c.ee s.mem
          (leafUpdate a (readDesc (memOf s) c.ee a) c.ha
            (c.dbmWritable (readDesc (memOf s) c.ee a).toNat && acc.write))) }
        { t with mem := (applyUpdate c.ee t.mem
          (leafUpdate a (readDesc (memOf t) c.ee a) c.ha
            (c.dbmWritable (readDesc (memOf t) c.ee a).toNat && acc.write))) } :=
      afStep_leaf2 hst ha8 c.ha (by rw [hw, Bool.and_false]) (by rw [hw, Bool.and_false])
    by_cases h1 : (!acc.fetch && (c.attrs acc (readDesc (memOf s) c.ee a).toNat).device &&
        !acc.aligned) = true
    · rw [ite_eq_left h1] at halt' ⊢
      exact hfl _ halt'
    rw [ite_eq_right h1] at halt' ⊢
    by_cases h2 : (acc.fetch && (c.attrs acc (readDesc (memOf s) c.ee a).toNat).device &&
        (c.el0Perms tp (readDesc (memOf s) c.ee a).toNat).x) = true
    · rw [ite_eq_left h2] at halt' ⊢
      rcases List.mem_append.mp halt' with hm | hm
      · obtain ⟨alt, halt, h⟩ := hfl _ hm
        exact ⟨alt, List.mem_append.mpr (.inl halt), h⟩
      · rw [List.mem_singleton] at hm; subst hm
        exact ⟨_, List.mem_append.mpr (.inr (List.mem_singleton_self _)),
          fun _ _ _ _ h => h, hok⟩
    rw [ite_eq_right h2] at halt' ⊢
    by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp (readDesc (memOf s) c.ee a).toNat).x
        else acc.read && !(c.el0Perms tp (readDesc (memOf s) c.ee a).toNat).r ||
          acc.write && !(c.el0Perms tp (readDesc (memOf s) c.ee a).toNat).w) = true)
    · rw [ite_eq_left h3] at halt' ⊢
      exact hfl _ halt'
    rw [ite_eq_right h3] at halt' ⊢
    rw [List.mem_singleton] at halt'; subst halt'
    exact ⟨_, List.mem_singleton_self _, fun _ _ _ _ h => h, hok⟩

/-! ## `PairReadScope` along an access-flag step -/

/-- One in-scope translation with backed normal outcomes survives an access-flag step. -/
theorem scope_transfer
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {ee : Bool} {s t : State} (hst : AFStep ee s t) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n' : Nat} (hce : c.ee = ee) (hha : c.ha = true)
    (hw : (accessOf acc true).write = false) (hsc : InScope s va acc c)
    (hback : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n', isMMIO (pa + i) = false) ∧ pa + n' ≤ 2 ^ 56 ∧
        (∀ i < n', ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) :
    InScope t va acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n', isMMIO (pa + i) = false) ∧ pa + n' ≤ 2 ^ 56 ∧
          (∀ i < n', ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) := by
  subst hce
  refine ⟨hSP.inScope_transport hsc hst.1
    (translate_reads_eq10 c _ _ _ va fun a ha => (hst.2.1 a ha).1) hst.2.2.1, ?_⟩
  intro alt' halt' pa a g p hok
  obtain ⟨alt, halt, hokf, hstep⟩ := translate_corr c s t _ va hha hw hst halt'
  obtain ⟨h1, h2, h3⟩ := hback alt halt pa a g p (hokf _ _ _ _ hok)
  exact ⟨h1, h2, fun i hi => hstep.2.2.1 _ (h3 i hi)⟩

theorem accessOf_load_write (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true).write = false := by
  simp [accessOf, Mem.accGPR0, Mem.accGPR]
  decide

/-- `PairReadScope` (both branches) survives an access-flag step whose states' configurations
all share the walk endianness `ee` and have `HA` on. -/
theorem pairReadScope_of_afStep
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {ee : Bool} {s t : State} (hst : AFStep ee s t)
    (hcfg : ∀ va c, cfgAt s va = some c → c.ee = ee ∧ c.ha = true)
    {va : BitVec 64} {n : Nat} {tag : Bool} (h : PairAlignedInScopeAtP va n tag s) :
    PairAlignedInScopeAtP va n tag t := by
  obtain ⟨hal, hall⟩ := h
  refine ⟨hal, fun D r hr => ?_⟩
  have hw := accessOf_load_write tag D r
  obtain ⟨hA, hB⟩ := hall D r hr
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨c, hsc, hback⟩ := hA hq
    obtain ⟨hce, hha⟩ := hcfg va c hsc.cfg
    exact ⟨c, scope_transfer hst hce hha hw hsc hback⟩
  · obtain ⟨c₁, c₂, hsc₁, hback₁, hsec⟩ := hB hq
    obtain ⟨hce₁, hha₁⟩ := hcfg va c₁ hsc₁.cfg
    obtain ⟨hsc₁', hback₁'⟩ := scope_transfer hst hce₁ hha₁ hw hsc₁ hback₁
    refine ⟨c₁, c₂, hsc₁', hback₁', fun alt₁' halt₁' => ?_⟩
    have hst₁ : AFStep c₁.ee s t := by rw [hce₁]; exact hst
    obtain ⟨alt₁, halt₁, -, hstep⟩ := translate_corr c₁ s t _ va hha₁ hw hst₁ halt₁'
    obtain ⟨hsc₂, hback₂⟩ := hsec alt₁ halt₁
    obtain ⟨hce₂, hha₂⟩ := hcfg _ c₂ ((cfgAt_with_mem s _ _).symm.trans hsc₂.cfg)
    exact scope_transfer hstep (hce₂.trans hce₁.symm) hha₂ hw hsc₂ hback₂

/-- **`pairReadScope_applyUpdate`.** `PairAlignedInScopeAtP va n tag` (one quantity or two halves)
survives the leaf update of any alternative of an EL0 READ translation at `s`.

A read walk's update is `none`, or (with `HA = 1`) the access-flag update of one descriptor. With
`HA = 1` an AF-clear leaf already gives `.ok` (the hardware sets AF instead of faulting), so
setting AF changes no normal outcome. With `HA = 0` there is no update. `HA` and the walk
endianness are shared by all of a state's configurations (`cfgAtSharedWalkControls`: one
`TCR_ELx` for both halves). -/
theorem pairReadScope_applyUpdate
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {s : State} {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt₀ : Alt}
    (hc₀ : cfgAt s va₀ = some c₀) (hw₀ : acc₀.write = false)
    (halt₀ : alt₀ ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    {va : BitVec 64} {n : Nat} {tag : Bool} (h : PairAlignedInScopeAtP va n tag s) :
    PairAlignedInScopeAtP va n tag { s with mem := applyUpdate c₀.ee s.mem alt₀.update } := by
  cases hu₀ : alt₀.update with
  | none => simpa only [applyUpdate] using h
  | some u₀ =>
    obtain ⟨a, ha8, hha0, hform⟩ :=
      translate_read_update_spec c₀ (memOf s) acc₀ va₀ hw₀ halt₀ hu₀
    rw [← hu₀, hform]
    refine pairReadScope_of_afStep (afStep_self_leaf c₀.ee s ha8) (fun va c hc => ?_) h
    have hsh := IsaWitness.Export.C3.cfgAtSharedWalkControls s va va₀ c c₀ hc hc₀
    exact ⟨hsh.2.1, hsh.2.2.1.trans hha0⟩

end IsaWitness.Release.TwoRun.PairReadScopeAF
