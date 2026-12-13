module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! # Store package S4: locality of a store's effects on other translations -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- `walkFrom_stable` for a walk that faults: a flags-only change of one descriptor that keeps AF
whenever the
hardware does not manage it leaves the fault and the reads as they were. -/
theorem walkFrom_stable_err (c : Cfg) (m m' : PhysMem) (va : BitVec 64) (A : Nat) (D' : BitVec 64)
    (hR : FlagsOnly (readDesc m c.ee A) D')
    (hAF : c.ha = false → D'.toNat.testBit 10 = (readDesc m c.ee A).toNat.testBit 10)
    (hm' : ∀ x, x % 8 = 0 → readDesc m' c.ee x = if x = A then D' else readDesc m c.ee x) :
    ∀ (fuel level base : Nat) (t : TablePerms) (r : List Nat) (e : FaultKind × Nat),
      base % 8 = 0 → c.walkFrom m va fuel level base t = (r, .error e) →
      c.walkFrom m' va fuel level base t = (r, .error e)
  | 0, level, base, t, r, e, _, h => by simpa only [Cfg.walkFrom] using h
  | fuel + 1, level, base, t, r, e, hb, h => by
    simp only [Cfg.walkFrom] at h ⊢
    have hx := descAddr_aligned c level base va hb
    rw [hm' _ hx]
    split at h
    · rename_i hoa
      simp only [hoa, ↓reduceIte]
      exact h
    · rename_i hoa
      simp only [hoa, Bool.false_eq_true, ↓reduceIte]
      have hR0 : FlagsOnly (readDesc m c.ee (c.descAddr level base va))
          (if c.descAddr level base va = A then D' else readDesc m c.ee (c.descAddr level base va))
              := by
        by_cases e : c.descAddr level base va = A
        · rw [if_pos e, e]; exact hR
        · rw [if_neg e]; intro k _ _; rfl
      have hAF0 : c.ha = false →
          (if c.descAddr level base va = A then D' else
              readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10
            = (readDesc m c.ee (c.descAddr level base va)).toNat.testBit 10 := by
        intro hh
        by_cases e : c.descAddr level base va = A
        · rw [if_pos e, e]; exact hAF hh
        · rw [if_neg e]
      revert h hR0 hAF0
      generalize hd1 : (if c.descAddr level base va = A then D' else
          readDesc m c.ee (c.descAddr level base va)) = d1
      generalize readDesc m c.ee (c.descAddr level base va) = d0 at hd1
      intro h hR0 hAF0
      simp only [hR0 0 (by omega) (by omega), hR0 1 (by omega) (by omega), hR0 16 (by omega) (by
          omega),
        hR0.nextTable, hR0.add, hR0.contiguous, hR0.outputAddr]
      by_cases e1 : (!d0.toNat.testBit 0) = true
      · simp only [e1, ↓reduceIte] at h ⊢
        exact h
      · simp only [e1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases e2 : (d0.toNat.testBit 1 && level != 3) = true
        · simp only [e2, ↓reduceIte] at h ⊢
          generalize hW : c.walkFrom m va fuel (level + 1) _ _ = W at h
          obtain ⟨r1, w1⟩ := W
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [walkFrom_stable_err c m m' va A D' hR hAF hm' fuel _ _ _ r1 e (nextTable_aligned c _)
              hW]
        · simp only [e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i he3
            simp only [he3, ↓reduceIte]
            split at h
            · rename_i hc1; simp only [hc1, ↓reduceIte]; exact h
            · rename_i hc1; simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              split at h
              · rename_i hc2; simp only [hc2, ↓reduceIte]; exact h
              · rename_i hc2; simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                split at h
                · rename_i hc3; simp only [hc3, ↓reduceIte]; exact h
                · rename_i hc3; simp only [hc3, Bool.false_eq_true, ↓reduceIte]
                  split at h
                  · rename_i hc4
                    have hha : c.ha = false := by
                      revert hc4; cases c.ha <;> simp
                    have hc4' : (!d1.toNat.testBit 10 && !c.ha) = true := by
                      rw [hAF0 hha]; exact hc4
                    simp only [hc4', ↓reduceIte]
                    exact h
                  · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
          · rename_i hc0
            simp only [hc0, Bool.false_eq_true, ↓reduceIte]
            exact h

theorem valid_new {m : PhysMem} {c : Cfg} {us : List LeafUpdate} (hv : ValidUpdates m c us) {u :
    LeafUpdate}
    (hu : u ∈ us) : ∃ db, (db = true → c.dbmWritable u.old.toNat = true) ∧ u.new = updVal u.old c.ha
        db := by
  obtain ⟨-, -, db, hdb, hl⟩ := hv.1 u hu
  refine ⟨db, hdb, ?_⟩
  rw [leafUpdate_eq] at hl
  split at hl
  · have e := Option.some.inj hl
    rw [← e]
  · cases hl

theorem updVal_bit10_noaf (d : BitVec 64) (db : Bool) :
    (updVal d false db).toNat.testBit 10 = d.toNat.testBit 10 := by
  rw [testBit_toNat_eq, testBit_toNat_eq, updVal_getLsbD]
  simp

/-- The walk after the updates of `us`: the same reads and fault, or the same leaf whose descriptor
is either
unchanged or one of the new descriptors. -/
theorem walk_after_updates (c : Cfg) (m : PhysMem) (us : List LeafUpdate) (hv : ValidUpdates m c us)
    (va : BitVec 64) :
    ∀ (l : List LeafUpdate) (mm : PhysMem), (∀ u ∈ l, u ∈ us) →
      (∀ x, x % 8 = 0 → readDesc mm c.ee x = readDesc m c.ee x ∨
        ∃ u ∈ us, u.addr = x ∧ readDesc mm c.ee x = u.new) →
      (∀ r e, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .error e) →
        c.walkFrom mm va 4 c.startLevel c.tableBase0 {} = (r, .error e)) →
      (∀ r lv a d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, a, d, t)) →
        ∃ d', c.walkFrom mm va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, a, d', t)) ∧
          (d' = d ∨ ∃ u ∈ us, u.addr = a ∧ d' = u.new)) →
      let mm' := l.foldl (fun m u => writeDesc m c.ee u.addr u.new) mm
      (∀ r e, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .error e) →
        c.walkFrom mm' va 4 c.startLevel c.tableBase0 {} = (r, .error e)) ∧
      (∀ r lv a d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, a, d, t)) →
        ∃ d', c.walkFrom mm' va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, a, d', t)) ∧
          (d' = d ∨ ∃ u ∈ us, u.addr = a ∧ d' = u.new)) := by
  intro l
  induction l with
  | nil => intro mm _ _ herr hok; exact ⟨herr, hok⟩
  | cons u l ih =>
    intro mm hl hinv herr hok
    have hu : u ∈ us := hl u List.mem_cons_self
    obtain ⟨ha8, hold, -⟩ := hv.1 u hu
    obtain ⟨db, hdb, hnew⟩ := valid_new hv hu
    -- the descriptor at u.addr before this write
    have hcur : readDesc mm c.ee u.addr = u.old ∨ readDesc mm c.ee u.addr = u.new := by
      rcases hinv u.addr ha8 with h | ⟨u', hu', he, h⟩
      · exact .inl (h.trans hold.symm)
      · have : u' = u := hv.2 u' hu' u hu he
        subst this
        exact .inr h
    have hR : FlagsOnly (readDesc mm c.ee u.addr) u.new := by
      rcases hcur with h | h
      · rw [h, hnew]; exact updVal_flagsOnly _ _ _
      · rw [h]; intro k _ _; rfl
    have hAFm : (readDesc mm c.ee u.addr).toNat.testBit 10 = true → u.new.toNat.testBit 10 = true :=
        by
      rcases hcur with h | h
      · rw [h, hnew]; exact updVal_af _ _ _
      · rw [h]; exact id
    have hAFe : c.ha = false → u.new.toNat.testBit 10 = (readDesc mm c.ee u.addr).toNat.testBit 10
        := by
      intro hh
      rcases hcur with h | h
      · rw [h, hnew, hh]; exact updVal_bit10_noaf _ _
      · rw [h]
    have hm' : ∀ x, x % 8 = 0 → readDesc (writeDesc mm c.ee u.addr u.new) c.ee x =
        if x = u.addr then u.new else readDesc mm c.ee x := by
      intro x hx
      by_cases e : x = u.addr
      · rw [if_pos e, e, readDesc_writeDesc]
      · rw [if_neg e, readDesc_writeDesc_other mm c.ee u.addr _ x ha8 hx e]
    simp only [List.foldl_cons]
    refine ih _ (fun u' h => hl u' (List.mem_cons_of_mem _ h)) ?_ ?_ ?_
    · intro x hx
      rw [hm' x hx]
      by_cases e : x = u.addr
      · rw [if_pos e]; exact .inr ⟨u, hu, e.symm, rfl⟩
      · rw [if_neg e]; exact hinv x hx
    · intro r e h
      exact walkFrom_stable_err c mm _ va u.addr u.new hR hAFe hm' 4 _ _ _ r e (tableBase0_aligned
          c) (herr r e h)
    · intro r lv a d t h
      obtain ⟨d1, hw1, hd1⟩ := hok r lv a d t h
      refine ⟨if a = u.addr then u.new else d1,
        walkFrom_stable c mm _ va u.addr u.new hR hAFm hm' 4 _ _ _ r lv a d1 t (tableBase0_aligned
            c) hw1, ?_⟩
      by_cases e : a = u.addr
      · rw [if_pos e]; exact .inr ⟨u, hu, e.symm, rfl⟩
      · rw [if_neg e]; exact hd1

/-- A translation after the updates of `us` reads the same descriptors and reaches the same PA (or
  fails alike). -/
theorem translate_after_updates (c : Cfg) (m : PhysMem) (us : List LeafUpdate) (hv : ValidUpdates m
    c us)
    (acc : Access) (va : BitVec 64) :
    (translate c (applyUs c.ee m us) acc va).reads = (translate c m acc va).reads ∧
      (okResult (translate c (applyUs c.ee m us) acc va)).map Prod.fst =
        (okResult (translate c m acc va)).map Prod.fst := by
  obtain ⟨herr, hok⟩ := walk_after_updates c m us hv va us m (fun _ h => h) (fun x _ => .inl rfl)
    (fun _ _ h => h) (fun r lv a d t h => ⟨d, h, .inl rfl⟩)
  change (∀ r e, _ → c.walkFrom (applyUs c.ee m us) va 4 c.startLevel c.tableBase0 {} = _) at herr
  change (∀ r lv a d t, _ → ∃ d', c.walkFrom (applyUs c.ee m us) va 4 c.startLevel c.tableBase0 {} =
      _ ∧ _) at hok
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, a, d, t, hw⟩
  · rw [translate_noleaf c _ acc va hc, translate_noleaf c _ acc va hc]; exact ⟨rfl, rfl⟩
  · rw [translate_walkErr c _ acc va hc (herr r (k, l) hw), translate_walkErr c _ acc va hc hw]
    exact ⟨rfl, rfl⟩
  · obtain ⟨d', hw', hd'⟩ := hok r lv a d t hw
    rcases hd' with rfl | ⟨u, hu, hua, hdu⟩
    · have ht : translate c (applyUs c.ee m us) acc va = translate c m acc va := by
        unfold translate; rw [hw', hw]
      rw [ht]; exact ⟨rfl, rfl⟩
    · -- the leaf's own descriptor carries an update of `us`
      have hrd := walkFrom_leaf_read c m va 4 _ _ _ lv a d t (by rw [hw])
      rw [hw] at hrd
      have hd : u.old = d := by rw [(hv.1 u hu).2.1, hua, ← hrd.2]
      obtain ⟨db, hdb, hnew⟩ := valid_new hv hu
      rw [hd] at hnew hdb
      subst hdu
      rw [hnew] at hw'
      have hfl := updVal_flagsOnly d c.ha db
      have h7 : c.dbmWritable d.toNat = true ∨ (updVal d c.ha db).toNat.testBit 7 = d.toNat.testBit
          7 := by
        cases db
        · exact .inr (updVal_bit7 d c.ha)
        · exact .inl (hdb rfl)
      have hat := hfl.attrs (c := c) acc
      have hp := hfl.el0Perms h7 t
      have hdbm : c.dbmWritable (updVal d c.ha db).toNat = c.dbmWritable d.toNat := by
        unfold Cfg.dbmWritable; rw [hfl 51 (by omega) (by omega)]
      obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m acc va
          hc hw
      obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ :=
        translate_ok_shape c _ acc va hc hw'
      simp only [hat, hp] at hal' hpf' hidv'
      rw [hdbm, ← hdbw] at hdbw'
      obtain rfl : al' = al := hal'.trans hal.symm
      obtain rfl : pf' = pf := hpf'.trans hpf.symm
      obtain rfl : idv' = idv := hidv'.trans hidv.symm
      subst hdbw'
      rw [he', he]
      refine ⟨rfl, ?_⟩
      have hout : c.outputAddr lv (c.leafBase lv (updVal d c.ha db).toNat) (updVal d c.ha db).toNat
          va =
          c.outputAddr lv (c.leafBase lv d.toNat) d.toNat va := hfl.outputAddr lv va
      have hk1 : (FaultKind.permission == FaultKind.alignment) = false := rfl
      have hk2 : (FaultKind.alignment == FaultKind.alignment) = true := rfl
      cases al' <;> cases idv' <;> cases pf' <;> cases afw <;> cases afw' <;> cases dbw' <;>
        simp only [okResult, fAlts, okAltOf, hout, hk1, hk2, Bool.false_eq_true, ↓reduceIte,
            List.flatMap_cons,
          List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.append_nil,
          Option.map_some, Option.map_none, Bool.false_and, Bool.true_and]

theorem memOf_fold (ee : Bool) (us : List LeafUpdate) (M0 : Std.ExtHashMap Nat (BitVec 8)) :
    (fun a => (us.foldl (fun M u => applyUpdate ee M (some u)) M0).getD a 0) =
      applyUs ee (fun a => M0.getD a 0) us := by
  induction us generalizing M0 with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold applyUs
    simp only [List.foldl_cons]
    rw [memOf_applyUpdate]

theorem fold_get?_out (ee : Bool) (us : List LeafUpdate) (M0 : Std.ExtHashMap Nat (BitVec 8)) (pa :
    Nat)
    (h : ∀ u ∈ us, ∀ i < 8, pa ≠ u.addr + i) :
    (us.foldl (fun M u => applyUpdate ee M (some u)) M0)[pa]? = M0[pa]? := by
  induction us generalizing M0 with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun u' hu' => h u' (List.mem_cons_of_mem _ hu')),
      UserView.applyUpdate_get?_outside ee M0 (some u) pa (fun u' hu' i hi he => by
        cases hu'; exact h u List.mem_cons_self i hi he.symm)]


theorem reads_acc_irrel (c : Cfg) (m : PhysMem) (acc1 acc2 : Access) (va : BitVec 64)
    (hf : acc1.fetch = acc2.fetch) : (translate c m acc1 va).reads = (translate c m acc2 va).reads
        := by
  have hv : c.vaOutOfRange acc1 va = c.vaOutOfRange acc2 va := by
    unfold Cfg.vaOutOfRange Cfg.addrTop; rw [hf]
  rcases translate_cases c m acc1 va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, a, d, t, hw⟩
  · rw [translate_noleaf c m acc1 va hc, translate_noleaf c m acc2 va (by rwa [hv] at hc)]
  · rw [translate_walkErr c m acc1 va hc hw, translate_walkErr c m acc2 va (by rwa [hv] at hc) hw]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, he1⟩ := translate_ok_shape c m acc1 va hc hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he2⟩ := translate_ok_shape c m acc2 va (by rwa [hv] at hc)
        hw
    rw [he1, he2]

/-- A successful translation's leaf update is at the walk's leaf. -/
theorem okResult_update_leaf (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) {pa : Nat} {U :
    LeafUpdate}
    (h : okResult (translate c m acc va) = some (pa, some U)) :
    ∃ r lv d t, c.walkFrom m va 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, U.addr, d, t)) := by
  have ⟨attrs, nG, gp, alts⟩ := UserView.okResult_singleton _ pa (some U) h
  obtain ⟨r, lv, a, d, t, -, hw, he⟩ :=
    ok_alt_src (alt := ⟨.ok pa attrs nG gp, some U⟩) (by rw [alts]; exact List.mem_singleton_self _)
        rfl
  have hu := congrArg Alt.update he
  simp only [okAltOf, leafUpdate_eq] at hu
  split at hu
  · have e := Option.some.inj hu
    subst e
    exact ⟨r, lv, d, t, hw⟩
  · cases hu

-- private: Step.Supply.Arch.Memory.Internal.StoreLocal declares the same name (C13); used only here
private theorem applyUpdate_get?_congr' (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (agree : a[pa]? = b[pa]?) :
    (applyUpdate ee a update)[pa]? = (applyUpdate ee b update)[pa]? := by
  cases update with
  | none => exact agree
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing a b with
    | nil => exact agree
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact agree

/-- **S4'** holds. -/
theorem storeLocality'_holds : StoreLocality' := by
  intro s s' W us x c hcfg hv hmem hc hreads hpa
  have hmU : (fun a => (us.foldl (fun M u => applyUpdate c.ee M (some u)) s.mem).getD a 0) =
      applyUs c.ee (memOf s) us := memOf_fold c.ee us s.mem
  have hcfg' : cfgAt s' x = some c := hcfg.trans hc
  -- a data translation on `s'` is the one on the updated descriptors
  have hT : ∀ acc : Access, acc.fetch = false →
      translate c (memOf s') acc x = translate c (applyUs c.ee (memOf s) us) acc x := by
    intro acc hf
    apply readSetLocal
    intro a ha i hi
    rw [(translate_after_updates c (memOf s) us hv acc x).1, reads_acc_irrel c _ acc readAccess x
        hf] at ha
    have hW := hreads a ha i hi
    show applyUs c.ee (memOf s) us (a + i) = s'.mem.getD (a + i) 0
    rw [← hmU]
    show (us.foldl (fun M u => applyUpdate c.ee M (some u)) s.mem).getD (a + i) 0 = s'.mem.getD (a +
        i) 0
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
    have := hmem (a + i) hW
    simp only [Std.ExtHashMap.get?_eq_getElem?] at this
    rw [this]
  have hfst : ∀ acc : Access, acc.fetch = false →
      (okResult (translate c (memOf s') acc x)).map Prod.fst = (okResult (translate c (memOf s) acc
          x)).map Prod.fst :=
    fun acc hf => by rw [hT acc hf]; exact (translate_after_updates c (memOf s) us hv acc x).2
  have hPA : el0ReadPA? s' x = el0ReadPA? s x := by
    unfold el0ReadPA?
    rw [hcfg', hc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have := hfst readAccess rfl
    unfold readAccess at this
    revert this
    cases okResult (translate c (memOf s') _ x) <;> cases okResult (translate c (memOf s) _ x) <;>
        simp
  refine ⟨?_, hPA, ?_⟩
  · unfold el0ReadByte?
    rw [hcfg', hc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hf := hfst readAccess rfl
    unfold readAccess at hf
    cases h1 : okResult (translate c (memOf s)
        { fetch := false, read := true, write := false, aligned := true } x)
      with
    | none =>
      rw [h1] at hf
      cases h2 : okResult (translate c (memOf s')
          { fetch := false, read := true, write := false, aligned := true } x)
      · rfl
      · rw [h2] at hf; cases hf
    | some p =>
      obtain ⟨pa, u⟩ := p
      rw [h1] at hf
      cases h2 : okResult (translate c (memOf s')
          { fetch := false, read := true, write := false, aligned := true } x)
        with
      | none => rw [h2] at hf; cases hf
      | some p2 =>
        obtain ⟨pa2, u2⟩ := p2
        rw [h2] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        subst pa2
        simp only [Option.bind_some]
        -- the byte's PA avoids `W` and the updated descriptors
        have hPAs : el0ReadPA? s x = some pa := by
          unfold el0ReadPA?; rw [hc]; simp only [Option.bind_eq_bind, Option.bind_some, h1]; rfl
        obtain ⟨hpW, hpU⟩ := hpa pa hPAs
        have hsame : s'.mem[pa]? = s.mem[pa]? := by
          have := hmem pa hpW
          simp only [Std.ExtHashMap.get?_eq_getElem?] at this
          rw [this, fold_get?_out c.ee us s.mem pa hpU]
        -- updates on either side sit at the walk's leaf
        have hgoal : (applyUpdate c.ee s'.mem u2)[pa]? = (applyUpdate c.ee s.mem u)[pa]? := by
          by_cases hin : ∃ U, (u = some U ∨ u2 = some U) ∧ U.addr ≤ pa ∧ pa < U.addr + 8
          · obtain ⟨U, hU, hlo, hhi⟩ := hin
            -- the leaf holding `pa` is not updated by `us`, so both translations agree
            have hleaf : ∀ u' ∈ us, u'.addr ≠ U.addr := by
              intro u' hu' he
              exact hpU u' hu' (pa - U.addr) (by omega) (by omega)
            obtain ⟨herr, hok⟩ := walk_after_updates c (memOf s) us hv x us (memOf s) (fun _ h => h)
              (fun x _ => .inl rfl) (fun _ _ h => h) (fun r lv a d t h => ⟨d, h, .inl rfl⟩)
            have hrd : ∃ r lv d t, c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {} =
                (r, .ok (lv, U.addr, d, t)) := by
              rcases hU with rfl | rfl
              · exact okResult_update_leaf c _ _ x h1
              · obtain ⟨r, lv, d, t, hw⟩ := okResult_update_leaf c _ _ x
                  (by rw [hT _ rfl] at h2; exact h2)
                rcases translate_cases c (memOf s)
                    { fetch := false, read := true, write := false, aligned := true } x
                  with hc0 | ⟨hc0, r0, k0, l0, hw0⟩ | ⟨hc0, r0, lv0, a0, d0, t0, hw0⟩
                · rw [translate_noleaf c _ _ x hc0] at h1; cases h1
                · rw [translate_walkErr c _ _ x hc0 hw0] at h1; cases h1
                · obtain ⟨d', hw', -⟩ := hok r0 lv0 a0 d0 t0 hw0
                  change c.walkFrom (applyUs c.ee (memOf s) us) x 4 c.startLevel c.tableBase0 {} = _
                      at hw'
                  rw [hw] at hw'
                  simp only [Prod.mk.injEq, Except.ok.injEq] at hw'
                  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hw'
                  exact ⟨_, _, _, _, hw0⟩
            obtain ⟨r, lv, d, t, hw⟩ := hrd
            obtain ⟨d', hw', hd'⟩ := hok r lv U.addr d t hw
            change c.walkFrom (applyUs c.ee (memOf s) us) x 4 c.startLevel c.tableBase0 {} = _
                at hw'
            rcases hd' with rfl | ⟨u', hu', he, -⟩
            · have ht : translate c (applyUs c.ee (memOf s) us)
                  { fetch := false, read := true, write := false, aligned := true } x =
                  translate c (memOf s)
                      { fetch := false, read := true, write := false, aligned := true } x := by
                unfold translate; rw [hw', hw]
              rw [hT _ rfl, ht, h1] at h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
              rw [← h2.2]
              exact applyUpdate_get?_congr' _ _ _ _ _ hsame
            · exact absurd he (hleaf u' hu')
          · have hout : ∀ w, (w = u ∨ w = u2) → UserView.OutsideLeafWrite w pa := by
              intro w hw U hU i hi he
              exact hin ⟨U, by rcases hw with rfl | rfl <;> simp [hU], by omega, by omega⟩
            rw [UserView.applyUpdate_get?_outside _ _ _ _ (hout u2 (.inr rfl)),
              UserView.applyUpdate_get?_outside _ _ _ _ (hout u (.inl rfl)), hsame]
        simp only [Std.ExtHashMap.get?_eq_getElem?, hgoal]
  · unfold el0Write?
    rw [hcfg', hc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact hfst _ rfl

end IsaWitness.Std.Mem.Store
