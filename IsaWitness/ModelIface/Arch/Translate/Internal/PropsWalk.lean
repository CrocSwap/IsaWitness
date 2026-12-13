/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsWalk
import IsaWitness.ModelIface.Arch.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Walk-structural properties of the translation spec (math-1)

Proofs of P1 (read-set locality), P2 (bounded reads), P3 (flag update), P4 (ok permits), P5 (fault ⇒
no update),
P6 (single alt), P7 (no leaf ⇔ walk fault) on the pure specification, by induction on the walk's
fuel.
-/

namespace IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The 8 bytes read decide the descriptor. -/
theorem readDesc_congr {m m' : PhysMem} (ee : Bool) {a : Nat} (h : ∀ i < 8, m (a + i) = m' (a + i))
    :
    readDesc m ee a = readDesc m' ee a := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3
      (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem agreeOn_cons {a : Nat} {as : List Nat} {m m' : PhysMem} (h : AgreeOn (a :: as) m m') :
    (∀ i < 8, m (a + i) = m' (a + i)) ∧ AgreeOn as m m' :=
  ⟨h a List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- **Walk locality**: the walk depends on memory only through the descriptors it reads. -/
theorem walkFrom_congr (c : Cfg) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (m m' : PhysMem),
      AgreeOn (c.walkFrom m va fuel level base t).1 m m' →
        c.walkFrom m' va fuel level base t = c.walkFrom m va fuel level base t
  | 0, level, base, t, m, m', _ => by simp only [Cfg.walkFrom]
  | fuel + 1, level, base, t, m, m', h => by
    simp only [Cfg.walkFrom] at h ⊢
    split
    · rfl
    · rename_i hoa
      rw [if_neg hoa] at h
      obtain ⟨h0, htl⟩ := agreeOn_cons h
      rw [← readDesc_congr c.ee h0]
      generalize readDesc m c.ee (c.descAddr level base va) = d at htl ⊢
      by_cases h1 : (!d.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : (d.toNat.testBit 1 && level != 3) = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at htl ⊢
          rw [walkFrom_congr c va fuel _ _ _ m m' htl]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

/-- Past the early checks, the reads of a translation are those of its walk. -/
theorem translate_reads (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
    (translate c m acc va).reads = (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).1 := by
  unfold translate
  rw [if_neg hc]
  generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = p
  obtain ⟨r, w⟩ := p
  cases w with
  | error e => rfl
  | ok v => rfl

/-- **P1** -/
theorem readSetLocal : ReadSetLocal := by
  intro c acc va m m' h
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold translate; rw [if_pos hc, if_pos hc]
  · rw [translate_reads c m acc va hc] at h
    unfold translate
    rw [if_neg hc, if_neg hc, walkFrom_congr c va 4 c.startLevel c.tableBase0 {} m m' h]


/-- The walk reads at most one descriptor per level from `level` down to 3. -/
theorem walkFrom_reads_le (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms), level ≤ 3 →
      (c.walkFrom m va fuel level base t).1.length ≤ 4 - level
  | 0, level, base, t, _ => by simp only [Cfg.walkFrom, List.length_nil]; omega
  | fuel + 1, level, base, t, hl => by
    simp only [Cfg.walkFrom]
    split
    · simp only [List.length_nil]; omega
    · generalize readDesc m c.ee (c.descAddr level base va) = d
      by_cases h1 : (!d.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte, List.length_cons, List.length_nil]; omega
      · by_cases h2 : (d.toNat.testBit 1 && level != 3) = true
        · have hl3 : level ≠ 3 := by
            intro e; subst e; simp at h2
          have ih := walkFrom_reads_le c m va fuel (level + 1) (c.nextTable d.toNat)
            (if c.hpd = true then t else t.add d.toNat) (by omega)
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [List.length_cons, List.length_nil] <;> omega

theorem startLevel_le (c : Cfg) : c.startLevel ≤ 3 := Nat.sub_le _ _

/-- **P2** -/
theorem readsBounded : ReadsBounded := by
  intro c m acc va
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold translate; rw [if_pos hc]; simp only [List.length_nil]; omega
  · rw [translate_reads c m acc va hc]
    exact walkFrom_reads_le c m va 4 _ _ _ (startLevel_le c)

/-- A walk fault is a translation, address-size or access-flag fault. -/
theorem walkFrom_err_kind (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (k : FaultKind) (l : Nat),
      (c.walkFrom m va fuel level base t).2 = .error (k, l) →
        k = .translation ∨ k = .addressSize ∨ k = .accessFlag
  | 0, level, base, t, k, l, h => by
    simp only [Cfg.walkFrom, Except.error.injEq, Prod.mk.injEq] at h; exact .inl h.1.symm
  | fuel + 1, level, base, t, k, l, h => by
    simp only [Cfg.walkFrom] at h
    split at h
    · simp only [Except.error.injEq, Prod.mk.injEq] at h; exact .inr (.inl h.1.symm)
    · revert h
      generalize readDesc m c.ee (c.descAddr level base va) = d
      intro h
      by_cases h1 : (!d.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte, Except.error.injEq, Prod.mk.injEq] at h; exact .inl h.1.symm
      · by_cases h2 : (d.toNat.testBit 1 && level != 3) = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h
          exact walkFrom_err_kind c m va fuel _ _ _ k l h
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h
          split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                  (try split at h) <;>
            simp only [Except.error.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
            first | exact .inl h.1.symm | exact .inr (.inl h.1.symm) | exact .inr (.inr h.1.symm)


/-- The shape of a translation whose walk reached a leaf, with its decisions named. -/
theorem translate_ok_shape (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) {r : List Nat} {level a : Nat} {d :
        BitVec 64}
    {t : TablePerms} (hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d,
        t))) :
    ∃ al pf idv afw dbw : Bool,
      al = (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) ∧
      pf = (if acc.fetch then !(c.el0Perms t d.toNat).x
            else (acc.read && !(c.el0Perms t d.toNat).r) || (acc.write && !(c.el0Perms t
                   d.toNat).w)) ∧
      idv = (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms t d.toNat).x) ∧
      afw = (c.ha && !d.toNat.testBit 10) ∧
      dbw = (c.dbmWritable d.toNat && acc.write) ∧
      translate c m acc va =
        { reads := r, leaf := some (level, a, d, t),
          alts := if al then fAlts level a d afw dbw .alignment
            else if idv then fAlts level a d afw dbw .permission ++
              [okAltOf c acc va level a d dbw]
            else if pf then fAlts level a d afw dbw .permission
            else [okAltOf c acc va level a d dbw],
          residuals := (if idv then [.instrDevice] else []) ++
            (if (al || pf || idv) && afw then [.afUpdateOnFault] else []) ++
            (if al && dbw then [.dbUpdateOnFault] else []) } :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, by unfold translate; rw [if_neg hc, hw]; rfl⟩

/-- A translation that faults before or during the walk. -/
theorem translate_noleaf (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) :
    (c.epd || c.vaOutOfRange acc va || c.e0pd) = true →
      translate c m acc va =
        { reads := [], leaf := none, alts := [{ outcome := .fault .translation 0, update := none }],
          residuals := [] } := by
  intro hc; unfold translate; rw [if_pos hc]

theorem translate_walkErr (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) {r : List Nat} {k : FaultKind} {l :
        Nat}
    (hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l))) :
    translate c m acc va =
      { reads := r, leaf := none, alts := [{ outcome := .fault k l, update := none }], residuals :=
          [] } := by
  unfold translate; rw [if_neg hc, hw]

/-- Case split of a translation: early fault, walk fault, or leaf. -/
theorem translate_cases (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) :
    (c.epd || c.vaOutOfRange acc va || c.e0pd) = true ∨
    (¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true ∧
      ∃ r k l, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l))) ∨
    (¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true ∧
      ∃ r level a d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d, t)))
          := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · exact .inl hc
  · rcases h : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨r, w⟩
    cases w with
    | error e => obtain ⟨k, l⟩ := e; exact .inr (.inl ⟨hc, r, k, l, rfl⟩)
    | ok v => obtain ⟨l, a, d, t⟩ := v; exact .inr (.inr ⟨hc, r, l, a, d, t, rfl⟩)

theorem leafUpdate_ff (a : Nat) (d : BitVec 64) : leafUpdate a d false false = none := by
  simp [leafUpdate]

/-- **P6** -/
theorem singleAlt : SingleAlt := by
  intro c m acc va
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc]; intro; rfl
  · rw [translate_walkErr c m acc va hc hw]; intro; rfl
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, -, -, he⟩ := translate_ok_shape c m acc va hc hw
    rw [he]
    cases al <;> cases idv <;> cases pf <;> cases afw <;> cases dbw <;> simp [fAlts, okAltOf]

/-- **P5** -/
theorem faultNoUpdate : FaultNoUpdate := by
  intro c m acc va alt k l hmem hout hres
  rcases translate_cases c m acc va with hc | ⟨hc, r, k', l', hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc] at hmem; rw [List.mem_singleton] at hmem; subst hmem; rfl
  · rw [translate_walkErr c m acc va hc hw]
      at hmem; rw [List.mem_singleton] at hmem; subst hmem; rfl
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, -, -, he⟩ := translate_ok_shape c m acc va hc hw
    rw [he] at hmem hres
    cases al <;> cases idv <;> cases pf <;> cases afw <;> cases dbw <;>
      simp [fAlts, okAltOf, leafUpdate_ff] at hmem hres <;> (try subst hmem) <;> simp_all

/-- **P7** -/
theorem noLeafIsWalkFault : NoLeafIsWalkFault := by
  intro c m acc va
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc]; simp
  · rw [translate_walkErr c m acc va hc hw]
    have hk := walkFrom_err_kind c m va 4 _ _ _ k l (by rw [hw])
    simp only [true_iff]
    exact ⟨k, l, rfl, hk⟩
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, -, -, he⟩ := translate_ok_shape c m acc va hc hw
    rw [he]
    cases al <;> cases idv <;> cases pf <;> cases afw <;> cases dbw <;> simp [fAlts, okAltOf]

theorem fAlts_outcome {level a : Nat} {d : BitVec 64} {afw dbw : Bool} {k : FaultKind} {x : Alt}
    (h : x ∈ fAlts level a d afw dbw k) : x.outcome = .fault k level := by
  unfold fAlts at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

/-- **P4** -/
theorem okPermits : OkPermits := by
  intro c m acc va alt pa at' nG gp hmem hout
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc, List.mem_singleton] at hmem; subst hmem; cases hout
  · rw [translate_walkErr c m acc va hc hw, List.mem_singleton] at hmem; subst hmem; cases hout
  · obtain ⟨al, pf, idv, afw, dbw, -, hpf, hidv, -, -, he⟩ := translate_ok_shape c m acc va hc hw
    rw [he] at hmem ⊢
    refine ⟨level, a, d, t, rfl, ?_⟩
    have key : idv = true ∨ pf = false := by
      cases al
      · cases idv
        · cases pf
          · exact .inr rfl
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
            rw [fAlts_outcome hmem] at hout; cases hout
        · exact .inl rfl
      · simp only [↓reduceIte] at hmem
        rw [fAlts_outcome hmem] at hout; cases hout
    rcases key with h | h
    · subst h
      have hx := hidv.symm
      simp only [Bool.and_eq_true] at hx
      rw [if_pos hx.1.1]; exact hx.2
    · subst h
      cases hf : acc.fetch
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
        constructor
        · intro hr; cases hpr : (c.el0Perms t d.toNat).r
          · simp [hr, hpr] at hpf
          · rfl
        · intro hw'; cases hpw : (c.el0Perms t d.toNat).w
          · simp [hw', hpw] at hpf
          · rfl
      · simp only [hf, ↓reduceIte] at hpf ⊢
        cases hx : (c.el0Perms t d.toNat).x
        · simp [hx] at hpf
        · rfl


/-- The leaf a walk reaches is one of its reads, and the descriptor is the one read there. -/
theorem walkFrom_leaf_read (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (l a : Nat) (d : BitVec 64) (t' : TablePerms),
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, d, t') →
        a ∈ (c.walkFrom m va fuel level base t).1 ∧ d = readDesc m c.ee a
  | 0, level, base, t, l, a, d, t', h => by simp only [Cfg.walkFrom, reduceCtorEq] at h
  | fuel + 1, level, base, t, l, a, d, t', h => by
    simp only [Cfg.walkFrom] at h ⊢
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i hoa
      simp only [hoa, Bool.false_eq_true, ↓reduceIte]
      revert h
      generalize hd : readDesc m c.ee (c.descAddr level base va) = d0
      intro h
      by_cases h1 : (!d0.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte, reduceCtorEq] at h
      · by_cases h2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h ⊢
          have ih := walkFrom_leaf_read c m va fuel _ _ _ l a d t' h
          exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h ⊢
          split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
                  (try split at h) <;>
            simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
            (obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.mem_cons_self, hd.symm⟩)

theorem fAlts_update {level a : Nat} {d : BitVec 64} {afw dbw : Bool} {k : FaultKind} {x : Alt}
    (h : x ∈ fAlts level a d afw dbw k) :
    ∃ af db, x.update = leafUpdate a d af db ∧ (af = true → afw = true) ∧ (db = true → dbw = true)
        := by
  unfold fAlts at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨af, haf, db, hdb, rfl⟩ := h
  refine ⟨af, db, rfl, ?_, ?_⟩
  · intro e; subst e; cases afw <;> simp_all
  · intro e; subst e; cases dbw <;> simp_all

theorem leafUpdate_bits {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (h : leafUpdate a d af db = some u) :
    u.addr = a ∧ u.old = d ∧
      (u.new ^^^ u.old) &&& ~~~((1#64 <<< 10) ||| (1#64 <<< 7)) = 0 ∧
      (u.new.getLsbD 10 ≠ u.old.getLsbD 10 → u.new.getLsbD 10 = true ∧ af = true) ∧
      (u.new.getLsbD 7 ≠ u.old.getLsbD 7 → u.new.getLsbD 7 = false ∧ db = true) := by
  have aux : ∀ n : BitVec 64, (if (n != d) = true then some { addr := a, old := d, new := n } else
      none) = some u →
      u = { addr := a, old := d, new := n } := by
    intro n hn; split at hn
    · exact (Option.some.inj hn).symm
    · cases hn
  unfold leafUpdate at h
  have hu := aux _ h
  subst hu
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have m10 : (1#64 <<< 10).getLsbD i = decide (i = 10) := by
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases h : i = 10
      · subst h; decide
      · have : ¬(i - 10 = 0 ∧ ¬ i < 10) := by omega
        simp only [h, decide_false]
        cases h1 : decide (i < 64) <;> cases h2 : decide (i < 10) <;> cases h3 : decide (i - 10 = 0)
            <;>
          simp_all <;> omega
    have m7 : (1#64 <<< 7).getLsbD i = decide (i = 7) := by
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases h : i = 7
      · subst h; decide
      · have : ¬(i - 7 = 0 ∧ ¬ i < 7) := by omega
        simp only [h, decide_false]
        cases h1 : decide (i < 64) <;> cases h2 : decide (i < 7) <;> cases h3 : decide (i - 7 = 0)
            <;>
          simp_all <;> omega
    cases af <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, m10,
          m7,
        BitVec.getLsbD_zero, decide_eq_true hi, Bool.true_and] <;>
      by_cases h10 : i = 10 <;> by_cases h7 : i = 7 <;> simp [h10, h7] <;> (try omega) <;>
      (cases d.getLsbD i <;> simp)
  · cases af <;> cases db <;> simp
  · cases af <;> cases db <;> simp

/-- **P3** -/
theorem updateIsFlags : UpdateIsFlags := by
  intro c m acc va alt u hmem hupd
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc, List.mem_singleton] at hmem; subst hmem; cases hupd
  · rw [translate_walkErr c m acc va hc hw, List.mem_singleton] at hmem; subst hmem; cases hupd
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, hafw, hdbw, he⟩ := translate_ok_shape c m acc va hc hw
    have hlr := walkFrom_leaf_read c m va 4 _ _ _ level a d t (by rw [hw])
    rw [hw] at hlr
    -- every alternative's update is a leaf update with af only under HA and db only when dbWould
    have hsrc : ∃ af db, alt.update = leafUpdate a d af db ∧ (af = true → c.ha = true) ∧
        (db = true → dbw = true) := by
      have hfa : ∀ k, alt ∈ fAlts level a d afw dbw k → ∃ af db, alt.update = leafUpdate a d af db ∧
          (af = true → c.ha = true) ∧ (db = true → dbw = true) := by
        intro k hk
        obtain ⟨af, db, h1, h2, h3⟩ := fAlts_update hk
        refine ⟨af, db, h1, fun e => ?_, h3⟩
        have := h2 e; rw [hafw] at this; simp only [Bool.and_eq_true] at this; exact this.1
      have hok : alt = okAltOf c acc va level a d dbw → ∃ af db, alt.update = leafUpdate a d af db ∧
          (af = true → c.ha = true) ∧ (db = true → dbw = true) := by
        intro e; subst e; exact ⟨c.ha, dbw, rfl, id, id⟩
      rw [he] at hmem
      simp only at hmem
      split at hmem
      · exact hfa _ hmem
      · split at hmem
        · rcases List.mem_append.1 hmem with h | h
          · exact hfa _ h
          · exact hok (List.mem_singleton.1 h)
        · split at hmem
          · exact hfa _ hmem
          · exact hok (List.mem_singleton.1 hmem)
    obtain ⟨af, db, hu, haf, hdb⟩ := hsrc
    rw [hupd] at hu
    obtain ⟨ha, ho, hx, h10, h7⟩ := leafUpdate_bits hu.symm
    rw [he]
    refine ⟨⟨level, d, t, by rw [ha], ho⟩, by rw [ha]; exact hlr.1, by rw [ho, ha]; exact hlr.2, hx,
      fun e => ⟨(h10 e).1, haf (h10 e).2⟩, fun e => ?_⟩
    obtain ⟨hn, hdb'⟩ := h7 e
    have := hdb hdb'
    rw [hdbw] at this
    simp only [Bool.and_eq_true] at this
    exact ⟨hn, this.2, by rw [ho]; exact this.1⟩

end IsaWitness.Std.Translate
