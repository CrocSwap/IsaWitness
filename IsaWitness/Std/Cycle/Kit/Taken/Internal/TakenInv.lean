/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.TakenMemStepsDefs
public import IsaWitness.Std.Cycle.DataMemory
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
public import IsaWitness.Std.Arch.Translate.ArchFactsProof.C3Flags
public import IsaWitness.Std.Arch.Translate.ArchFactsProof.C3Shared
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.TakenMemStepsDefs

/-!
# S3 write side: `TakenMem` bookkeeping

Step lemmas for the memory a program leaves behind when it takes an exception after earlier writes. `TakenInv s e`
is an invariant from the instruction's start state `s` to an intermediate state `e`:
- tags unchanged;
- every changed byte lies in the page of an ok write translation from `s`, or inside a descriptor some walk from `s`
  reads;
- every descriptor some walk from `s` reads has changed in flag bits only.

`TakenInv` implies `TakenMem` (`takenMem_of_inv`). It is kept by:
- a data store into the page of an ok EL0 write translation from `s` (`takenInv_page`, `takenInv_store`), using
  `DataMemoryBacked.tablesProtected`;
- a walk's own AF/dirty update (`takenInv_update`), using C3 `walkUpdateIsFlags` and `cfgAtSharedWalkControls`.

Descriptors are tracked by `DescStep` (flags only, AF only set, AP[2] only on DBM-writable leaves), under which a walk
at a later state reads the same descriptors and succeeds only where the walk from `s` does, at the same physical
address (`walkFrom_flags`, `translate_flags`, `takenInv_translate`). So the second walk of a page-crossing store,
which runs after the first half's update and data, can be used through `takenInv_store_at` / `takenInv_update_at`.
-/

public section

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

open Translate in
/-- Every address a walk reads is 8-byte aligned. -/
theorem walkFrom_reads_aligned (c : Translate.Cfg) (m : Translate.PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : Translate.TablePerms), base % 8 = 0 →
      ∀ d ∈ (c.walkFrom m va fuel level base t).1, d % 8 = 0
  | 0, level, base, t, _ => by simp [Cfg.walkFrom]
  | fuel + 1, level, base, t, hb => by
    have ha := descAddr_aligned c level base va hb
    simp only [Cfg.walkFrom]
    split
    · simp
    · generalize readDesc m c.ee (c.descAddr level base va) = d0
      by_cases h1 : (!d0.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rintro d rfl; exact ha
      · by_cases h2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.mem_cons]
          rintro d (rfl | hd)
          · exact ha
          · exact walkFrom_reads_aligned c m va fuel _ _ _ (nextTable_aligned c _) d hd
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] <;> (rintro d rfl; exact ha)

open Translate in
/-- Every descriptor address a translation reads is 8-byte aligned. -/
theorem translate_reads_aligned (c : Translate.Cfg) (m : Translate.PhysMem) (acc : Translate.Access) (va : BitVec 64) :
    ∀ d ∈ (translate c m acc va).reads, d % 8 = 0 := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold translate; simp [hc]
  · rw [translate_reads c m acc va hc]
    exact walkFrom_reads_aligned c m va 4 _ _ _ (tableBase0_aligned c)

theorem memOf_eq_of_get?_eq {s1 s2 : State} {a : Nat} (h : s1.mem.get? a = s2.mem.get? a) :
    Translate.memOf s1 a = Translate.memOf s2 a := by
  unfold Translate.memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h]

theorem flagsOnly_refl (d : BitVec 64) : Translate.FlagsOnly d d := fun _ _ _ => rfl

theorem flagsOnly_trans {d1 d2 d3 : BitVec 64} (h12 : Translate.FlagsOnly d1 d2) (h23 : Translate.FlagsOnly d2 d3) :
    Translate.FlagsOnly d1 d3 := fun k h7 h10 => (h23 k h7 h10).trans (h12 k h7 h10)

theorem descStep_refl (c : Translate.Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨flagsOnly_refl d, id, fun _ => rfl, .inr rfl⟩

/-- A hardware update of a descriptor that already made a `DescStep` from `d0` keeps it one. -/
theorem descStep_updVal {c : Translate.Cfg} {d0 d1 : BitVec 64} {af db : Bool} (h : DescStep c d0 d1)
    (haf : af = true → c.ha = true) (hdb : db = true → c.dbmWritable d1.toNat = true) :
    DescStep c d0 (Translate.updVal d1 af db) := by
  obtain ⟨hf, h10, hha, h7⟩ := h
  have hdbm : c.dbmWritable d1.toNat = c.dbmWritable d0.toNat := by
    unfold Translate.Cfg.dbmWritable; rw [hf 51 (by omega) (by omega)]
  refine ⟨flagsOnly_trans hf (Translate.updVal_flagsOnly d1 af db), fun h0 => ?_, fun hh => ?_, ?_⟩
  · have h1 := h10 h0
    rw [Translate.testBit_toNat_eq] at h1 ⊢
    rw [Translate.updVal_getLsbD]; simp [h1]
  · have haf0 : af = false := by
      cases af
      · rfl
      · exact absurd (haf rfl) (by simp [hh])
    have e := hha hh
    rw [Translate.testBit_toNat_eq, Translate.testBit_toNat_eq] at e
    rw [Translate.testBit_toNat_eq, Translate.testBit_toNat_eq, Translate.updVal_getLsbD, haf0]
    simpa using e
  · rcases h7 with hw | h7
    · exact .inl hw
    · cases db
      · refine .inr ?_
        rw [Translate.testBit_toNat_eq, Translate.testBit_toNat_eq] at h7
        rw [Translate.testBit_toNat_eq, Translate.testBit_toNat_eq, Translate.updVal_getLsbD]
        simpa using h7
      · exact .inl (hdbm ▸ hdb rfl)

theorem walkRel_err (c : Translate.Cfg) (r : List Nat) (e : Translate.FaultKind × Nat) :
    WalkRel c (r, .error e) (r, .error e) := ⟨rfl, .inl ⟨e, rfl, rfl⟩⟩

theorem walkRel_cons {c : Translate.Cfg} {p p' : (List Nat × Except (Translate.FaultKind × Nat) (Nat × Nat × BitVec 64 × Translate.TablePerms))} (a : Nat) (h : WalkRel c p p') :
    WalkRel c (a :: p.1, p.2) (a :: p'.1, p'.2) := ⟨by simp only [h.1], h.2⟩

open Translate in
/-- A walk over descriptors each of which made a `DescStep` reads the same descriptors and ends alike (C3 for an
arbitrary access: the AF/dirty changes of earlier updates change no walk decision but the leaf's own flags). -/
theorem walkFrom_flags (c : Translate.Cfg) (m m' : Translate.PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : Translate.TablePerms), base % 8 = 0 →
      (∀ y ∈ (c.walkFrom m va fuel level base t).1, DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) →
      WalkRel c (c.walkFrom m va fuel level base t) (c.walkFrom m' va fuel level base t)
  | 0, level, base, t, _, _ => by
    simp only [Cfg.walkFrom]; exact walkRel_err _ _ _
  | fuel + 1, level, base, t, hb, H => by
    simp only [Cfg.walkFrom] at H ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [hoa, ↓reduceIte]; exact walkRel_err _ _ _
    · simp only [hoa, Bool.false_eq_true, ↓reduceIte] at H ⊢
      have hR := H _ List.mem_cons_self
      have Ht := fun y hy => H y (List.mem_cons_of_mem _ hy)
      clear H
      revert hR Ht
      generalize readDesc m c.ee (c.descAddr level base va) = d0
      generalize readDesc m' c.ee (c.descAddr level base va) = d1
      intro hR Ht
      have key : (!d1.toNat.testBit 10 && !c.ha) = (!d0.toNat.testBit 10 && !c.ha) := by
        cases hha : c.ha
        · rw [hR.2.2.1 hha]
        · simp
      simp only [hR.1 0 (by omega) (by omega), hR.1 1 (by omega) (by omega), hR.1 16 (by omega) (by omega),
        hR.1.nextTable, hR.1.add, hR.1.contiguous, hR.1.outputAddr, key]
      refine walkRel_cons _ ?_
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte]; exact walkRel_err _ _ _
      · simp only [e1, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
        by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e2, ↓reduceIte] at Ht ⊢
          exact walkFrom_flags c m m' va fuel _ _ _ (nextTable_aligned c _) Ht
        · simp only [e2, Bool.false_eq_true, ↓reduceIte] at Ht ⊢
          by_cases e3 : (d0.toNat.testBit 1 || c.blockOK level) = true
          · simp only [e3, ↓reduceIte]
            split
            · rename_i h4; (try simp only [h4, ↓reduceIte]); exact walkRel_err _ _ _
            · rename_i h4; (try simp only [h4, Bool.false_eq_true, ↓reduceIte])
              split
              · rename_i h5; (try simp only [h5, ↓reduceIte]); exact walkRel_err _ _ _
              · rename_i h5; (try simp only [h5, Bool.false_eq_true, ↓reduceIte])
                split
                · rename_i h6; (try simp only [h6, ↓reduceIte]); exact walkRel_err _ _ _
                · rename_i h6; (try simp only [h6, Bool.false_eq_true, ↓reduceIte])
                  split
                  · rename_i h7; (try simp only [h7, ↓reduceIte]); exact walkRel_err _ _ _
                  · rename_i h7; (try simp only [h7, Bool.false_eq_true, ↓reduceIte])
                    exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl, rfl, hR⟩⟩
          · simp only [e3, Bool.false_eq_true, ↓reduceIte]; exact walkRel_err _ _ _

open Translate in
/-- A translation over descriptors each of which made a `DescStep` reads the same descriptors, and each of its
successful alternatives reaches the physical address, attributes and bits of a successful alternative of the
original translation. -/
theorem translate_flags (c : Translate.Cfg) (m m' : Translate.PhysMem) (acc : Translate.Access) (va : BitVec 64)
    (H : ∀ y ∈ (translate c m acc va).reads, DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) :
    (translate c m' acc va).reads = (translate c m acc va).reads ∧
    ∀ alt' ∈ (translate c m' acc va).alts, ∀ pa attrs nG gp, alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (translate c m acc va).alts, alt.outcome = .ok pa attrs nG gp := by
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc, translate_noleaf c m' acc va hc]
    refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
    simp only [List.mem_singleton] at h'; subst h'; cases ho
  · have hrel := walkFrom_flags c m m' va 4 _ _ _ (tableBase0_aligned c)
      (by rw [translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, he'⟩ | ⟨l', a', d', d'', t', ho, -, -⟩)⟩ := hrel
    · simp only [Except.error.injEq] at he; subst he
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .error (k, l)) := Prod.ext hr he'
      rw [translate_walkErr c m acc va hc hw, translate_walkErr c m' acc va hc hw']
      refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
      simp only [List.mem_singleton] at h'; subst h'; cases ho
    · cases ho
  · have hrel := walkFrom_flags c m m' va 4 _ _ _ (tableBase0_aligned c)
      (by rw [translate_reads c m acc va hc] at H; exact H)
    rw [hw] at hrel
    obtain ⟨hr, (⟨e, he, -⟩ | ⟨l', a', d', d'', t', ho, ho', hD⟩)⟩ := hrel
    · cases he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      have hw' : c.walkFrom m' va 4 c.startLevel c.tableBase0 {} = (r, .ok (level, a, d'', t)) := Prod.ext hr ho'
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m acc va hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ := translate_ok_shape c m' acc va hc hw'
      have hdbm : c.dbmWritable d''.toNat = c.dbmWritable d.toNat := by
        unfold Cfg.dbmWritable; rw [hD.1 51 (by omega) (by omega)]
      simp only [hD.1.attrs, hD.1.el0Perms hD.2.2.2] at hal' hpf' hidv'
      rw [hdbm] at hdbw'
      have e1 : al' = al := hal'.trans hal.symm
      have e2 : pf' = pf := hpf'.trans hpf.symm
      have e3 : idv' = idv := hidv'.trans hidv.symm
      have e4 : dbw' = dbw := hdbw'.trans hdbw.symm
      subst e1 e2 e3 e4
      rw [he, he']
      have hokEq : (okAltOf c acc va level a d'' dbw').outcome = (okAltOf c acc va level a d dbw').outcome := by
        simp only [okAltOf, hD.1.outputAddr, hD.1.attrs, hD.1 11 (by omega) (by omega), hD.1 50 (by omega) (by omega)]
      have hfault : ∀ (f : Bool) (k : FaultKind) (x : Alt), x ∈ fAlts level a d'' f dbw' k →
          ∀ pa attrs nG gp, x.outcome ≠ .ok pa attrs nG gp := fun f k x hx pa attrs nG gp h => by
        rw [fAlts_outcome hx] at h; cases h
      refine ⟨rfl, fun alt' h' pa attrs nG gp ho => ?_⟩
      have hgood : ∀ L : List Alt, okAltOf c acc va level a d dbw' ∈ L →
          alt' = okAltOf c acc va level a d'' dbw' → ∃ alt ∈ L, alt.outcome = .ok pa attrs nG gp :=
        fun L hL heq => ⟨_, hL, by rw [← hokEq, ← heq]; exact ho⟩
      by_cases hal : al' = true
      · simp only [hal, ↓reduceIte] at h' ⊢; exact absurd ho (hfault _ _ _ h' pa attrs nG gp)
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        by_cases hidv : idv' = true
        · simp only [hidv, ↓reduceIte] at h' ⊢
          rcases List.mem_append.mp h' with h' | h'
          · exact absurd ho (hfault _ _ _ h' pa attrs nG gp)
          · exact hgood _ (List.mem_append_right _ (List.mem_singleton_self _)) (List.mem_singleton.mp h')
        · simp only [hidv, Bool.false_eq_true, ↓reduceIte] at h' ⊢
          by_cases hpf : pf' = true
          · simp only [hpf, ↓reduceIte] at h' ⊢; exact absurd ho (hfault _ _ _ h' pa attrs nG gp)
          · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h' ⊢
            exact hgood _ (List.mem_singleton_self _) (List.mem_singleton.mp h')

theorem takenInv_dom {s e : State} (h : TakenInv s e) (a : Nat) :
    (s.mem.get? a).isSome → (e.mem.get? a).isSome :=
  h.2.2.2 a

theorem takenInv_refl (s : State) : TakenInv s s :=
  ⟨rfl, fun _ h => absurd rfl h, fun _ c _ _ _ _ => descStep_refl c _, fun _ h => h⟩

/-- `TakenInv s _` depends on the later state through its memory and tags only. -/
theorem takenInv_congr {s e t : State} (hm : t.mem = e.mem) (ht : t.tags = e.tags) (h : TakenInv s e) :
    TakenInv s t := by
  have hmo : Translate.memOf t = Translate.memOf e := by unfold Translate.memOf; rw [hm]
  obtain ⟨htag, hloc, hflag, hdom⟩ := h
  exact ⟨ht.trans htag, fun a ha => hloc a (hm ▸ ha), fun va c acc hc d hd => hmo ▸ hflag va c acc hc d hd,
    fun a ha => hm ▸ hdom a ha⟩

/-- The invariant gives the signed `TakenMem`. -/
theorem takenMem_of_inv {s e : State} (h : TakenInv s e) : TakenMem s e := by
  obtain ⟨htag, hloc, hflag, -⟩ := h
  unfold TakenMem
  refine ⟨htag, fun a ha => ?_⟩
  rcases hloc a ha with hp | ⟨va, c, acc, hc, d, hd, hlo, hhi⟩
  · exact .inl hp
  · exact .inr ⟨va, c, acc, hc, d, hd, hlo, hhi, (hflag va c acc hc d hd).1⟩

/-- A step that changes memory only inside the page of an ok EL0 data-write translation from `s`, keeps tags,
and preserves memory domain keeps the invariant. The walk descriptors from `s` lie outside that page (`tablesProtected`). -/
theorem takenInv_page {s e e' : State} (hB : DataMemoryBacked s) (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool} (hok : alt.outcome = .ok pa attrs nG gp)
    (htags : e'.tags = e.tags) (hmem : ∀ a, e'.mem.get? a ≠ e.mem.get? a → a / 4096 = pa / 4096)
    (hdom' : ∀ a, (e.mem.get? a).isSome → (e'.mem.get? a).isSome) :
    TakenInv s e' := by
  obtain ⟨htag, hloc, hflag, hdom⟩ := hI
  refine ⟨htags.trans htag, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_, fun a ha => hdom' a (hdom a ha)⟩
  · by_cases he : e'.mem.get? a = e.mem.get? a
    · exact hloc a (he ▸ ha)
    · exact .inl ⟨va, c, acc, hcfg, hw, alt, halt, pa, attrs, nG, gp, hok, hmem a he⟩
  · have hprot := hB.tablesProtected va c hcfg acc hf hw alt halt pa attrs nG gp hok va' c' hc' acc' d hd
    unfold pageBase at hprot
    have hsame : Translate.readDesc (Translate.memOf e') c'.ee d = Translate.readDesc (Translate.memOf e) c'.ee d := by
      apply Translate.readDesc_congr
      intro i hi
      apply memOf_eq_of_get?_eq
      apply Classical.byContradiction
      intro hne
      have := hmem (d + i) hne
      omega
    rw [hsame]
    exact hflag va' c' acc' hc' d hd

private theorem storeBytes_isSome {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : (m.get? a).isSome) :
    ((Mem.Store.storeBytes m pa v).get? a).isSome := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (m0.get? a).isSome → ((ps.foldl (fun acc p => acc.insert p.1 p.2) m0).get? a).isSome := by
    intro ps
    induction ps with
    | nil => intro m0 hm0; exact hm0
    | cons p ps ih =>
      intro m0 hm0
      refine ih _ ?_
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
  exact hfold _ m h

/-- `n` bytes stored at `pa` inside one page of an ok EL0 data-write translation from `s` keep the invariant. -/
theorem takenInv_store {s e e' : State} (hB : DataMemoryBacked s) (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool} (hok : alt.outcome = .ok pa attrs nG gp)
    {n : Nat} (v : BitVec (8 * n)) (hpage : ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Mem.Store.storeBytes e.mem pa v) :
    TakenInv s e' := by
  refine takenInv_page hB hI hcfg hf hw halt hok htags (fun a ha => ?_) (fun a ha => ?_)
  · apply Classical.byContradiction
    intro hp
    apply ha
    rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
    exact Mem.Store.storeBytes_getElem?_out e.mem pa v a fun i hi he => hp (he ▸ hpage i hi)
  · rw [hmem]
    exact storeBytes_isSome e.mem pa v a ha

/-- A walk's own AF/dirty update keeps the invariant. The walk runs at the intermediate state `e` under a
configuration of `s`, and reads what the same walk from `s` reads. -/
theorem takenInv_update {s e e' : State} (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hreads : (Translate.translate c (Translate.memOf e) acc va).reads =
      (Translate.translate c (Translate.memOf s) acc va).reads)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts)
    {u : Translate.LeafUpdate} (hu : alt.update = some u)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Translate.applyUpdate c.ee e.mem (some u)) :
    TakenInv s e' := by
  obtain ⟨htag, hloc, hflag, hdom⟩ := hI
  obtain ⟨hA8, hAr, hold, af, db, haf, hdb, hlu⟩ :=
    ArchFacts.walkUpdateIsFlags c (Translate.memOf e) acc va alt u halt hu
  have hnew : u.new = Translate.updVal u.old af db := by
    rw [Translate.leafUpdate_eq] at hlu
    split at hlu
    · rw [← Option.some.inj hlu]
    · nomatch hlu
  have hAs : u.addr ∈ (Translate.translate c (Translate.memOf s) acc va).reads := hreads ▸ hAr
  have hm' : Translate.memOf e' = Translate.writeDesc (Translate.memOf e) c.ee u.addr u.new := by
    unfold Translate.memOf
    rw [hmem]
    exact Mem.Store.memOf_applyUpdate c.ee e.mem u
  refine ⟨htags.trans htag, fun a ha => ?_, fun va' c' acc' hc' d hd => ?_,
    fun a ha => by rw [hmem]; exact Mem.Store.applyUpdate_isSome c.ee e.mem (some u) a (hdom a ha)⟩
  · by_cases he : e'.mem.get? a = e.mem.get? a
    · exact hloc a (he ▸ ha)
    · refine .inr ⟨va, c, acc, hcfg, u.addr, hAs, ?_⟩
      apply Classical.byContradiction
      intro hout
      apply he
      rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      exact UserView.applyUpdate_get?_outside c.ee e.mem (some u) a fun u' hu' i hi hia => by
        cases hu'; omega
  · obtain ⟨-, hee, hha, hhd⟩ := ArchFacts.cfgAtSharedWalkControls s va va' c c' hcfg hc'
    have hd8 := translate_reads_aligned c' (Translate.memOf s) acc' va' d hd
    rw [hm', hee]
    by_cases hda : d = u.addr
    · subst hda
      rw [Translate.readDesc_writeDesc, hnew]
      have h0 := hflag va' c' acc' hc' u.addr hd
      rw [show Translate.readDesc (Translate.memOf e) c'.ee u.addr = u.old by rw [hold, hee]] at h0
      refine descStep_updVal h0 (fun h => hha ▸ haf h) (fun h => ?_)
      have := (hdb h).2
      unfold Translate.Cfg.dbmWritable at this ⊢
      rw [← hha, ← hhd]; exact this
    · rw [Translate.readDesc_writeDesc_other _ _ _ _ _ hA8 hd8 hda]
      exact hflag va' c' acc' hc' d hd

/-- Under the invariant, a translation at the intermediate state `e` (under a configuration of `s`) reads what the
same translation from `s` reads, and each of its successful alternatives is one of the translation from `s`
(physical address, attributes and bits): the claim (i) of the page-crossing forms, from C3. -/
theorem takenInv_translate {s e : State} (hI : TakenInv s e) {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt s va = some c) (acc : Translate.Access) :
    (Translate.translate c (Translate.memOf e) acc va).reads = (Translate.translate c (Translate.memOf s) acc va).reads ∧
    ∀ alt' ∈ (Translate.translate c (Translate.memOf e) acc va).alts, ∀ pa attrs nG gp,
      alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts, alt.outcome = .ok pa attrs nG gp :=
  translate_flags c (Translate.memOf s) (Translate.memOf e) acc va fun y hy => hI.2.2.1 va c acc hcfg y hy

/-- `takenInv_store` for a store whose translation ran at the intermediate state `e` (the second half of a
page-crossing store). -/
theorem takenInv_store_at {s e e' : State} (hB : DataMemoryBacked s) (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool} (hok : alt.outcome = .ok pa attrs nG gp)
    {n : Nat} (v : BitVec (8 * n)) (hpage : ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Mem.Store.storeBytes e.mem pa v) :
    TakenInv s e' := by
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate hI hcfg acc).2 alt halt pa attrs nG gp hok
  exact takenInv_store hB hI hcfg hf hw h0 ho0 v hpage htags hmem

/-- `takenInv_update` for a walk at the intermediate state `e`, its reads discharged by `takenInv_translate`. -/
theorem takenInv_update_at {s e e' : State} (hI : TakenInv s e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts)
    {u : Translate.LeafUpdate} (hu : alt.update = some u)
    (htags : e'.tags = e.tags) (hmem : e'.mem = Translate.applyUpdate c.ee e.mem (some u)) :
    TakenInv s e' :=
  takenInv_update hI hcfg (takenInv_translate hI hcfg acc).1 halt hu htags hmem

/-- **A successful store keeps the invariant.** A store described by `StorePost` from an intermediate state `e`
(translation under a configuration of `sX`, a data write; the leaf update, then the bytes, inside one page) keeps
`TakenInv sX`, given that it keeps tags. -/
theorem takenInv_storePost {sX e e' : State} (hB : DataMemoryBacked sX) (hI : TakenInv sX e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt sX va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.StorePost e (Translate.translate c (Translate.memOf e) acc va) c.ee n v e')
    (htags : e'.tags = e.tags) :
    TakenInv sX e' := by
  obtain ⟨alt, halt, pa, attrs, nG, gp, hok, -, hmem, -⟩ := hpost
  let mid : State := { e with mem := Translate.applyUpdate c.ee e.mem alt.update }
  have hmid : TakenInv sX mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr (e := e) (by simp [mid, hu, Translate.applyUpdate]) rfl hI
    | some u =>
      exact takenInv_update_at hI hcfg halt hu rfl (by simp [mid, hu])
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate hI hcfg acc).2 alt halt pa attrs nG gp hok
  exact takenInv_store hB hmid hcfg hf hw h0 ho0 v (hpage alt halt pa attrs nG gp hok) htags hmem

end IsaWitness.Std.Cycle
