/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

private theorem field_congr_bits' {x y hi lo : Nat}
    (h : ∀ k, lo ≤ k → k ≤ hi → y.testBit k = x.testBit k) :
    field y hi lo = field x hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hk : k < hi + 1 - lo
  · simp only [hk, decide_true, Bool.true_and]; exact h (lo + k) (by omega) (by omega)
  · simp only [hk, decide_false, Bool.false_and]

private theorem granuleBits_ge' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem fo_field {d d' : BitVec 64} (h : FlagsOnly d d') (hi lo : Nat)
    (hk : ∀ k, lo ≤ k → k ≤ hi → k ≠ 7 ∧ k ≠ 10) :
    field d'.toNat hi lo = field d.toNat hi lo :=
  field_congr_bits' fun k h1 h2 => h k (hk k h1 h2).1 (hk k h1 h2).2

private theorem fo_nextTable {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d') :
    c.nextTable d'.toNat = c.nextTable d.toNat := by
  have := granuleBits_ge' c.tgx
  unfold Translate.Cfg.nextTable; dsimp only
  rw [fo_field h 47 (granuleBits c.tgx) (fun k _ _ => by omega),
      fo_field h 15 12 (fun k _ _ => by omega)]

private theorem fo_leafBase {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) :
    c.leafBase level d'.toNat = c.leafBase level d.toNat := by
  have := granuleBits_ge' c.tgx
  unfold Translate.Cfg.leafBase; dsimp only
  rw [fo_field h 47 _ (fun k _ _ => by omega), fo_field h 15 12 (fun k _ _ => by omega)]

private theorem fo_contiguous {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) :
    c.contiguous level d'.toNat = c.contiguous level d.toNat := by
  unfold Translate.Cfg.contiguous; rw [h 52 (by omega) (by omega)]

private theorem fo_outputAddr {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (level : Nat) (va : BitVec 64) :
    c.outputAddr level (c.leafBase level d'.toNat) d'.toNat va =
      c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
  unfold Translate.Cfg.outputAddr; rw [fo_leafBase h level, fo_contiguous h level]

private theorem fo_add {d d' : BitVec 64} (h : FlagsOnly d d') (t : TablePerms) :
    t.add d'.toNat = t.add d.toNat := by
  unfold TablePerms.add
  rw [fo_field h 62 61 (fun k _ _ => by omega), h 60 (by omega) (by omega),
      h 59 (by omega) (by omega)]

private theorem fo_attrs {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (acc : Access) :
    c.attrs acc d'.toNat = c.attrs acc d.toNat := by
  unfold Translate.Cfg.attrs
  rw [fo_field h 4 2 (fun k _ _ => by omega), fo_field h 9 8 (fun k _ _ => by omega)]

private theorem field76_and1' (x : Nat) : field x 7 6 &&& 1 = field x 6 6 := by
  rw [Nat.and_one_is_mod]; unfold field; exact Nat.mod_mod_of_dvd _ (by decide)

private theorem fo_el0Perms {c : Translate.Cfg} {d d' : BitVec 64} (h : FlagsOnly d d')
    (h7 : c.dbmWritable d.toNat = true ∨ d'.toNat.testBit 7 = d.toNat.testBit 7) (t : TablePerms) :
    c.el0Perms t d'.toNat = c.el0Perms t d.toNat := by
  have hdbm : c.dbmWritable d'.toNat = c.dbmWritable d.toNat := by
    unfold Translate.Cfg.dbmWritable; rw [h 51 (by omega) (by omega)]
  unfold Translate.Cfg.el0Perms
  rw [hdbm, h 54 (by omega) (by omega)]
  rcases h7 with h7 | h7
  · simp only [h7, ↓reduceIte]
    rw [field76_and1', field76_and1', fo_field h 6 6 (fun k _ _ => by omega)]
  · have : field d'.toNat 7 6 = field d.toNat 7 6 := field_congr_bits' fun k h1 h2 => by
      by_cases e : k = 7
      · subst e; exact h7
      · exact h k e (by omega)
    rw [this]

private def WalkRel' (c : Translate.Cfg)
    (p p' : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  p'.1 = p.1 ∧
  ((∃ e, p.2 = .error e ∧ p'.2 = .error e) ∨
   (∃ l a d d' t, p.2 = .ok (l, a, d, t) ∧ p'.2 = .ok (l, a, d', t) ∧ Cycle.DescStep c d d'))

private theorem walkRel_err' (c : Translate.Cfg) (r : List Nat) (e : FaultKind × Nat) :
    WalkRel' c (r, .error e) (r, .error e) := ⟨rfl, .inl ⟨e, rfl, rfl⟩⟩

private theorem walkRel_cons' {c : Translate.Cfg}
    {p p' : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)}
    (a : Nat) (h : WalkRel' c p p') :
    WalkRel' c (a :: p.1, p.2) (a :: p'.1, p'.2) := ⟨by simp only [h.1], h.2⟩

private theorem walkFrom_flags' (c : Translate.Cfg) (m m' : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      (∀ y ∈ (c.walkFrom m va fuel level base t).1,
        Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) →
      WalkRel' c (c.walkFrom m va fuel level base t) (c.walkFrom m' va fuel level base t)
  | 0, _, _, _, _ => by simp only [Translate.Cfg.walkFrom]; exact walkRel_err' _ _ _
  | fuel + 1, level, base, t, H => by
    simp only [Translate.Cfg.walkFrom] at H ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [hoa, ↓reduceIte]; exact walkRel_err' _ _ _
    · simp only [hoa, Bool.false_eq_true, ↓reduceIte] at H ⊢
      have hR := H _ List.mem_cons_self
      have Ht := fun y hy => H y (List.mem_cons_of_mem _ hy)
      clear H; revert hR Ht
      generalize readDesc m c.ee (c.descAddr level base va) = d0
      generalize readDesc m' c.ee (c.descAddr level base va) = d1
      intro hR Ht
      have key : (!d1.toNat.testBit 10 && !c.ha) = (!d0.toNat.testBit 10 && !c.ha) := by
        cases hha : c.ha
        · rw [hR.2.2.1 hha]
        · simp
      simp only [hR.1 0 (by omega) (by omega), hR.1 1 (by omega) (by omega),
        hR.1 16 (by omega) (by omega),
        fo_nextTable hR.1, fo_add hR.1, fo_contiguous hR.1, fo_outputAddr hR.1, key]
      refine walkRel_cons' _ ?_
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte]; exact walkRel_err' _ _ _
      · simp only [e1, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
        by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e2, ↓reduceIte] at Ht ⊢
          exact walkFrom_flags' c m m' va fuel _ _ _ Ht
        · simp only [e2, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
          by_cases e3 : (d0.toNat.testBit 1 || c.blockOK level) = true
          · simp only [e3, ↓reduceIte]
            split
            · rename_i h4; (try simp only [h4, ↓reduceIte]); exact walkRel_err' _ _ _
            · rename_i h4; (try simp only [h4, Bool.false_eq_true, ↓reduceIte])
              split
              · rename_i h5; (try simp only [h5, ↓reduceIte]); exact walkRel_err' _ _ _
              · rename_i h5; (try simp only [h5, Bool.false_eq_true, ↓reduceIte])
                split
                · rename_i h6; (try simp only [h6, ↓reduceIte]); exact walkRel_err' _ _ _
                · rename_i h6; (try simp only [h6, Bool.false_eq_true, ↓reduceIte])
                  split
                  · rename_i h7; (try simp only [h7, ↓reduceIte]); exact walkRel_err' _ _ _
                  · rename_i h7; (try simp only [h7, Bool.false_eq_true, ↓reduceIte])
                    exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl, rfl, hR⟩⟩
          · simp only [e3, Bool.false_eq_true, ↓reduceIte]; exact walkRel_err' _ _ _

theorem translate_flags'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m m' : PhysMem) (acc : Access) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m acc va).reads,
      Cycle.DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) :
    (translate c m' acc va).reads = (translate c m acc va).reads ∧
    ∀ alt' ∈ (translate c m' acc va).alts, ∀ pa attrs nG gp, alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (translate c m acc va).alts, alt.outcome = .ok pa attrs nG gp := by
  rcases hPW.translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [hPW.translate_noleaf c m acc va hc, hPW.translate_noleaf c m' acc va hc]
    refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
    simp only [List.mem_singleton] at h'; subst h'; cases ho
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, he'⟩ | ⟨l', a', d', d'', t', ho, -, -⟩)⟩ := hrel
    · simp only [Except.error.injEq] at he; subst he
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l)) :=
        Prod.ext hr he'
      rw [hPW.translate_walkErr c m acc va hc hw, hPW.translate_walkErr c m' acc va hc hw']
      refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
      simp only [List.mem_singleton] at h'; subst h'; cases ho
    · cases ho
  · have hrel := walkFrom_flags' c m m' va 4 _ _ _
      (by rw [hPW.translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, -⟩ | ⟨l', a', d', d'', t', ho, ho', hD⟩)⟩ := hrel
    · cases he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d'', t)) :=
        Prod.ext hr ho'
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ :=
        hPW.translate_ok_shape c m acc va hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ :=
        hPW.translate_ok_shape c m' acc va hc hw'
      have hdbm : c.dbmWritable d''.toNat = c.dbmWritable d.toNat := by
        unfold Translate.Cfg.dbmWritable; rw [hD.1 51 (by omega) (by omega)]
      simp only [fo_attrs hD.1, fo_el0Perms hD.1 hD.2.2.2] at hal' hpf' hidv'
      rw [hdbm] at hdbw'
      have e1 : al' = al := hal'.trans hal.symm
      have e2 : pf' = pf := hpf'.trans hpf.symm
      have e3 : idv' = idv := hidv'.trans hidv.symm
      have e4 : dbw' = dbw := hdbw'.trans hdbw.symm
      subst e1 e2 e3 e4
      rw [he, he']
      have hokEq : (okAltOf c acc va level a d'' dbw').outcome =
          (okAltOf c acc va level a d dbw').outcome := by
        simp only [okAltOf, fo_outputAddr hD.1, fo_attrs hD.1,
          hD.1 11 (by omega) (by omega), hD.1 50 (by omega) (by omega)]
      have hfault : ∀ (f : Bool) (k : FaultKind) (x : Alt), x ∈ fAlts level a d'' f dbw' k →
          ∀ pa attrs nG gp, x.outcome ≠ .ok pa attrs nG gp := fun f k x hx pa attrs nG gp h => by
        rw [hPW.fAlts_outcome hx] at h; cases h
      refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
      have hgood : ∀ L : List Alt, okAltOf c acc va level a d dbw' ∈ L →
          alt' = okAltOf c acc va level a d'' dbw' →
          ∃ alt ∈ L, alt.outcome = .ok pa attrs nG gp := fun L hmem heq =>
        ⟨okAltOf c acc va level a d dbw', hmem, hokEq.symm.trans (heq ▸ ho)⟩
      by_cases h1 : al' = true
      · simp only [h1, ↓reduceIte] at h' ⊢; exact absurd ho (hfault _ _ _ h' _ _ _ _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        by_cases h2 : idv' = true
        · simp only [h2, ↓reduceIte] at h' ⊢
          rcases List.mem_append.mp h' with hm | hm
          · exact absurd ho (hfault _ _ _ hm _ _ _ _)
          · exact hgood _ (List.mem_append_right _ (List.mem_singleton_self _))
              (List.mem_singleton.mp hm)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h' ⊢
          by_cases h3 : pf' = true
          · simp only [h3, ↓reduceIte] at h' ⊢; exact absurd ho (hfault _ _ _ h' _ _ _ _)
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h' ⊢
            exact hgood _ (List.mem_singleton_self _) (List.mem_singleton.mp h')

theorem takenInv_dom' {s e : State} (h : Cycle.TakenInv s e) (a : Nat) :
    (s.mem.get? a).isSome → (e.mem.get? a).isSome :=
  h.2.2.2 a

theorem takenInv_congr' {s e t : State} (hm : t.mem = e.mem) (ht : t.tags = e.tags)
    (h : Cycle.TakenInv s e) : Cycle.TakenInv s t := by
  have hmo : Translate.memOf t = Translate.memOf e := by unfold Translate.memOf; rw [hm]
  obtain ⟨htag, hloc, hflag, hdom⟩ := h
  exact ⟨ht.trans htag, fun a ha => hloc a (hm ▸ ha),
    fun va c acc hc d hd => hmo ▸ hflag va c acc hc d hd, fun a ha => hm ▸ hdom a ha⟩

theorem takenInv_translate'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s e : State} (hI : Cycle.TakenInv s e) {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt s va = some c) (acc : Access) :
    (translate c (memOf e) acc va).reads = (translate c (memOf s) acc va).reads ∧
    ∀ alt' ∈ (translate c (memOf e) acc va).alts, ∀ pa attrs nG gp,
      alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (translate c (memOf s) acc va).alts, alt.outcome = .ok pa attrs nG gp :=
  translate_flags' c (memOf s) (memOf e) acc va fun y hy => hI.2.2.1 va c acc hcfg y hy

end IsaWitness.Std.Cycle.Proof.S3V2Surge
