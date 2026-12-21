/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Flags
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport

/-!
# C3: EL0 reads outside the updated descriptor bytes are unaffected by a hardware flag update

The update rewrites one 8-aligned descriptor, changing only AF (bit 10) and AP[2] (bit 7) (C3a). An
EL0 read walk
sees the same decisions in either memory (`Translate.Proof.PropsUpd`'s flag-only walk facts, run in
both
directions), so it reaches the same physical address; the byte read there lies outside both the
update and the
read's own AF update of its leaf.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false
set_option linter.unusedSectionVars false

omit hMF in
/-- The EL0 data-read access of the views. -/
private abbrev accR : Access := { fetch := false, read := true, write := false, aligned := true }

private theorem FlagsOnly.symm' {d d' : BitVec 64} (h : FlagsOnly d d') : FlagsOnly d' d := fun k a
    b => (h k a b).symm

/-- `walkFrom_stable` with the AF premise needed only when hardware AF management is off (so it also
runs from the
updated memory back to the original one). -/
private theorem walkFrom_stable' (c : Cfg) (m m' : PhysMem) (va : BitVec 64) (A : Nat) (D' : BitVec
    64)
    (hR : FlagsOnly (readDesc m c.ee A) D')
    (hAF : c.ha = false → (readDesc m c.ee A).toNat.testBit 10 = true → D'.toNat.testBit 10 = true)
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
        · rw [ite_eq_left e, e]; exact hR
        · rw [ite_eq_right e]; intro k _ _; rfl
      have hAF0 : c.ha = false → (readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10 =
          true →
          (if c.descAddr level base va = A then D' else
              readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10
            = true := by
        intro hha
        by_cases e : c.descAddr level base va = A
        · rw [ite_eq_left e, e]; exact hAF hha
        · rw [ite_eq_right e]; exact id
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
          rw [walkFrom_stable' c m m' va A D' hR hAF hm' fuel _ _ _ r1 l a d t' (nextTable_aligned c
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
                        · have := hAF0 hha h10; simp [this] at hh
                      · simp [hha] at hh
                    simp only [hc4', Bool.false_eq_true, ↓reduceIte]
                    simp only [Prod.mk.injEq, Except.ok.injEq] at h
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                    rw [hd1]
          · rename_i hc0; simp only [hc0, Bool.false_eq_true, ↓reduceIte]
            simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h

private theorem okResult_fAlts (r : List Nat) (lf : Option (Nat × Nat × BitVec 64 × TablePerms)) (rs
    : List Residual)
    (level a : Nat) (d : BitVec 64) (afw dbw : Bool) (k : FaultKind) :
    okResult { reads := r, leaf := lf, alts := fAlts level a d afw dbw k, residuals := rs } = none
        := by
  unfold okResult fAlts
  cases afw <;> cases hk : (k == FaultKind.alignment && dbw) <;> simp

/-- The EL0 read translation after a flag-only change of the 8-aligned descriptor at `A`: both fail,
or both
succeed at the same physical address, each performing (only) its AF update of its own aligned leaf.
-/
private theorem readTranslate_stable (c : Cfg) (m m' : PhysMem) (x : BitVec 64) (A : Nat) (old new :
    BitVec 64)
    (hA8 : A % 8 = 0) (hold : readDesc m c.ee A = old) (hfl : FlagsOnly old new)
    (hAFf : old.toNat.testBit 10 = true → new.toNat.testBit 10 = true)
    (hAFb : c.ha = false → new.toNat.testBit 10 = true → old.toNat.testBit 10 = true)
    (h7 : c.dbmWritable old.toNat = true ∨ new.toNat.testBit 7 = old.toNat.testBit 7)
    (hm' : ∀ y, y % 8 = 0 → readDesc m' c.ee y = if y = A then new else readDesc m c.ee y) :
    (okResult (translate c m accR x) = none ∧ okResult (translate c m' accR x) = none) ∨
    ∃ pa a d, a % 8 = 0 ∧ okResult (translate c m accR x) = some (pa, leafUpdate a d c.ha false) ∧
      okResult (translate c m' accR x) = some (pa, leafUpdate a (if a = A then new else d) c.ha
          false) := by
  rcases translate_cases c m accR x with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · left
    rw [translate_noleaf c m accR x hc, translate_noleaf c m' accR x hc]
    exact ⟨rfl, rfl⟩
  · left
    refine ⟨by rw [translate_walkErr c m accR x hc hw]; rfl, ?_⟩
    rcases translate_cases c m' accR x with
        hc' | ⟨-, r', k', l', hw'⟩ | ⟨-, r', level', a', d', t', hw'⟩
    · exact absurd hc' hc
    · rw [translate_walkErr c m' accR x hc hw']; rfl
    · exfalso
      have hm'' : ∀ y, y % 8 = 0 → readDesc m c.ee y = if y = A then old else
          readDesc m' c.ee y := by
        intro y hy
        by_cases e : y = A
        · rw [ite_eq_left e, e, hold]
        · rw [ite_eq_right e, hm' y hy, ite_eq_right e]
      have hRA : readDesc m' c.ee A = new := by rw [hm' A hA8, ite_eq_left rfl]
      have hw2 := walkFrom_stable' c m' m x A old (by rw [hRA]; exact FlagsOnly.symm' hfl)
        (by rw [hRA]; exact hAFb) hm'' 4 _ _ _ r' level' a' d' t' (tableBase0_aligned c) hw'
      rw [hw] at hw2
      simp only [Prod.mk.injEq, reduceCtorEq, and_false] at hw2
  · have hlr := walkFrom_leaf_read c m x 4 _ _ _ level a d t (by rw [hw])
    rw [hw] at hlr
    have ha8 := walkFrom_leaf_aligned c m x 4 _ _ _ level a d t (tableBase0_aligned c) (by rw [hw])
    have hw' := walkFrom_stable c m m' x A new (by rw [hold]; exact hfl) (by rw [hold]; exact hAFf)
        hm' 4 _ _ _
      r level a d t (tableBase0_aligned c) hw
    have hfd : FlagsOnly d (if a = A then new else d) := by
      by_cases e : a = A
      · rw [ite_eq_left e, hlr.2, e, hold]; exact hfl
      · rw [ite_eq_right e]; intro k _ _; rfl
    have h7d : c.dbmWritable d.toNat = true ∨
        (if a = A then new else d).toNat.testBit 7 = d.toNat.testBit 7 := by
      by_cases e : a = A
      · rw [ite_eq_left e, hlr.2, e, hold]; exact h7
      · rw [ite_eq_right e]; exact .inr rfl
    obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m accR x hc
        hw
    obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ := translate_ok_shape c m'
        accR x hc hw'
    simp only [hfd.attrs, hfd.el0Perms h7d] at hal' hpf' hidv'
    have e1 : al = al' := hal.trans hal'.symm
    have e2 : pf = pf' := hpf.trans hpf'.symm
    have e3 : idv = idv' := hidv.trans hidv'.symm
    subst e1 e2 e3
    simp only [accR, Bool.not_false, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and]
        at hal hidv hdbw hdbw'
    subst hal hidv hdbw hdbw'
    rw [he, he']
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases pf
    · right
      refine ⟨_, a, d, ha8, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, okResult, okAltOf]
      rw [hfd.outputAddr]
    · left
      simp only [↓reduceIte]
      exact ⟨okResult_fAlts .., okResult_fAlts ..⟩

/-- Reading a byte outside every update an `Option` names leaves the map's byte. -/
private theorem get?_applyUpdate_outside (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (uo :
    Option LeafUpdate) (pa : Nat)
    (h : ∀ w, uo = some w → pa < w.addr ∨ w.addr + 8 ≤ pa) : (applyUpdate ee M uo).get? pa = M.get?
        pa := by
  cases uo with
  | none => rfl
  | some w => exact updateBytesFrame ee M w pa (h w rfl)

private theorem leafUpdate_addr {a : Nat} {d : BitVec 64} {af db : Bool} {w : LeafUpdate}
    (h : leafUpdate a d af db = some w) : w.addr = a := (leafUpdate_bits h).1

/-- The byte the read finds, before and after the flag update. -/
private theorem byte_stable (ee : Bool) (M M' : Std.ExtHashMap Nat (BitVec 8)) (A a pa : Nat) (d d'
    : BitVec 64) (af : Bool)
    (hpa : pa < A ∨ A + 8 ≤ pa) (hM : M'.get? pa = M.get? pa) (ha : a % 8 = 0) (hA : A % 8 = 0)
    (hd : a ≠ A → d' = d) :
    (applyUpdate ee M' (leafUpdate a d' af false)).get? pa = (applyUpdate ee M (leafUpdate a d af
        false)).get? pa := by
  by_cases hin : a ≤ pa ∧ pa < a + 8
  · have hne : a ≠ A := by intro e; subst e; omega
    rw [hd hne]
    cases hu : leafUpdate a d af false with
    | none => exact hM
    | some w =>
      rw [get?_applyUpdate_some, get?_applyUpdate_some, leafUpdate_addr hu, ite_eq_left hin,
          ite_eq_left hin]
  · have out : ∀ e : BitVec 64, ∀ w, leafUpdate a e af false = some w → pa < w.addr ∨ w.addr + 8 ≤
      pa := by
      intro e w hw; rw [leafUpdate_addr hw]; omega
    rw [get?_applyUpdate_outside ee M' _ pa (out d'), get?_applyUpdate_outside ee M _ pa (out d),
        hM]

private theorem updVal_bit10_noaf (d : BitVec 64) (db : Bool) :
    (updVal d false db).toNat.testBit 10 = d.toNat.testBit 10 := by
  rw [testBit_toNat_eq, testBit_toNat_eq, updVal_getLsbD]; simp

/-- **C3**, from the shared walk controls of the two VAs. -/
theorem walkUpdatePreservesEl0Read_of (hS : CfgAtSharedWalkControls) : WalkUpdatePreservesEl0Read :=
    by
  intro s s' va' x acc' c' alt u hc' hmem hupd hregs hmemS hdisj
  have hcfg : cfgAt s' x = cfgAt s x := IsaWitness.Std.Translate.Proof.cfgAt_regs_only s s' x hregs
  cases hcx : cfgAt s x with
  | none => simp only [el0ReadPA?, el0ReadByte?, hcfg, hcx, Option.bind_eq_bind, Option.bind_none,
              and_self]
  | some c =>
    obtain ⟨-, hee, hha, hhd⟩ := hS s x va' c c' hcx hc'
    obtain ⟨hA8, -, hold, af, db, haf, hdb, hlu⟩ := walkUpdateIsFlags c' (memOf s) acc' va' alt u
        hmem hupd
    have hnew : u.new = updVal u.old af db := by
      rw [leafUpdate_eq] at hlu
      split at hlu
      · exact (congrArg LeafUpdate.new (Option.some.inj hlu)).symm
      · cases hlu
    rw [← hee] at hold
    -- the updated memory, as bytes
    have hmS : memOf s' = writeDesc (memOf s) c.ee u.addr u.new := by
      funext y
      rw [memOf_eq, memOf_eq]
      simp only [hmemS, get?_applyUpdate_some, writeDesc, updByte_eq, hee]
      split <;> rfl
    have hm' : ∀ y, y % 8 = 0 → readDesc (memOf s') c.ee y = if y = u.addr then u.new else
        readDesc (memOf s) c.ee y := by
      intro y hy
      rw [hmS]
      by_cases e : y = u.addr
      · rw [ite_eq_left e, e, readDesc_writeDesc]
      · rw [ite_eq_right e, readDesc_writeDesc_other (memOf s) c.ee u.addr _ y hA8 hy e]
    have hfl : FlagsOnly u.old u.new := by rw [hnew]; exact updVal_flagsOnly _ _ _
    have hAFf : u.old.toNat.testBit 10 = true → u.new.toNat.testBit 10 = true := by
      rw [hnew]; exact updVal_af _ _ _
    have hAFb : c.ha = false → u.new.toNat.testBit 10 = true → u.old.toNat.testBit 10 = true := by
      intro h0
      have : af = false := by
        cases af
        · rfl
        · have := haf rfl; rw [← hha, h0] at this; cases this
      rw [hnew, this, updVal_bit10_noaf]; exact id
    have h7 : c.dbmWritable u.old.toNat = true ∨ u.new.toNat.testBit 7 = u.old.toNat.testBit 7 := by
      cases db
      · right; rw [hnew]; exact updVal_bit7 _ _
      · left
        have := (hdb rfl).2
        unfold Cfg.dbmWritable at this ⊢
        rw [hha, hhd]; exact this
    rcases readTranslate_stable c (memOf s) (memOf s') x u.addr u.old u.new hA8 hold.symm hfl hAFf
        hAFb h7 hm' with
      ⟨h1, h2⟩ | ⟨pa, a, d, ha8, h1, h2⟩
    · simp only [accR] at h1 h2
      simp only [el0ReadPA?, el0ReadByte?, hcfg, hcx, Option.bind_eq_bind, Option.bind_some, h1, h2,
        Option.bind_none, and_self]
    · have hpa : pa < u.addr ∨ u.addr + 8 ≤ pa := by
        have hr : el0ReadPA? s x = some pa := by
          simp only [accR] at h1
          simp only [el0ReadPA?, hcx, Option.bind_eq_bind, Option.bind_some, h1]
          try rfl
        have := hdisj pa hr
        by_cases hlt : pa < u.addr
        · exact .inl hlt
        · right
          by_cases hge : u.addr + 8 ≤ pa
          · exact hge
          · exact absurd (by omega : pa = u.addr + (pa - u.addr)) (this (pa - u.addr) (by omega))
      have hM : s'.mem.get? pa = s.mem.get? pa := by rw [hmemS]; exact updateBytesFrame _ _ _ _ hpa
      simp only [accR] at h1 h2
      simp only [el0ReadPA?, el0ReadByte?, hcfg, hcx, Option.bind_eq_bind, Option.bind_some, h1, h2,
          true_and]
      rw [byte_stable c.ee s.mem s'.mem u.addr a pa d _ c.ha hpa hM ha8 hA8 (fun h =>
          ite_eq_right h)]

end IsaWitness.Std.ArchFacts
