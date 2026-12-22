module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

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

/-! # Store package S2d: a single store crossing a 16-byte boundary (per-byte path) -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- A successful translation's leaf update is the one its walk's leaf determines. -/
theorem okResult_update_of_walk (c : Cfg) (m : PhysMem) (acc : Access) (x : BitVec 64) {pa : Nat}
    {u : Option LeafUpdate} (h : okResult (translate c m acc x) = some (pa, u)) {r : List Nat} {lv a
        : Nat}
    {d : BitVec 64} {t : TablePerms}
    (hw : c.walkFrom m x 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, a, d, t))) :
    u = leafUpdate a d c.ha (c.dbmWritable d.toNat && acc.write) := by
  have ⟨attrs, nG, gp, alts⟩ := UserView.okResult_singleton _ pa u h
  obtain ⟨r', lv', a', d', t', -, hw', he⟩ :=
    ok_alt_src (alt := ⟨.ok pa attrs nG gp, u⟩) (by rw [alts]; exact List.mem_singleton_self _) rfl
  rw [hw] at hw'
  simp only [Prod.mk.injEq, Except.ok.injEq] at hw'
  obtain ⟨-, -, rfl, rfl, -⟩ := hw'
  have hu := congrArg Alt.update he
  simp only [okAltOf] at hu
  exact hu

/-- The update of a successful translation is a valid one (`ValidUpdates` of a singleton). -/
theorem valid_of_okResult (c : Cfg) (m : PhysMem) (acc : Access) (x : BitVec 64) {pa : Nat} {U :
    LeafUpdate}
    (h : okResult (translate c m acc x) = some (pa, some U)) :
    U.addr % 8 = 0 ∧ U.old = readDesc m c.ee U.addr ∧
      ∃ db, (db = true → c.dbmWritable U.old.toNat = true) ∧ leafUpdate U.addr U.old c.ha db = some
          U := by
  obtain ⟨r, lv, d, t, hw⟩ := okResult_update_leaf c m acc x h
  have hu := okResult_update_of_walk c m acc x h hw
  have hrd := walkFrom_leaf_read c m x 4 _ _ _ lv U.addr d t (by rw [hw])
  rw [hw] at hrd
  have hal := walkFrom_leaf_aligned c m x 4 _ _ _ lv U.addr d t (tableBase0_aligned c) (by rw [hw])
  have hold : U.old = d := by
    rw [leafUpdate_eq] at hu
    split at hu
    · rw [Option.some.inj hu]
    · cases hu
  refine ⟨hal, hold.trans hrd.2, c.dbmWritable d.toNat && acc.write, ?_, ?_⟩
  · intro hdb; rw [hold]; simp only [Bool.and_eq_true] at hdb; exact hdb.1
  · rw [hold, hu]

/-- A translation after valid updates `us`: the same reads and PA, and either the same update or
(when the update
of its own leaf is among `us`) none. `hcons`: any update of `us` at this walk's leaf is this
translation's. -/
theorem translate_after_valid (c : Cfg) (m : PhysMem) (us : List LeafUpdate) (hv : ValidUpdates m c
    us)
    (acc : Access) (x : BitVec 64) {pa : Nat} {u : Option LeafUpdate}
    (h : okResult (translate c m acc x) = some (pa, u))
    (hcons : ∀ U ∈ us, ∀ r lv d t, c.walkFrom m x 4 c.startLevel c.tableBase0 {} = (r, .ok (lv,
        U.addr, d, t)) →
      u = some U) :
    (translate c (applyUs c.ee m us) acc x).reads = (translate c m acc x).reads ∧
      (okResult (translate c (applyUs c.ee m us) acc x) = some (pa, u) ∨
        (∃ U ∈ us, u = some U ∧ okResult (translate c (applyUs c.ee m us) acc x) = some (pa, none)))
            := by
  obtain ⟨-, hok⟩ := walk_after_updates c m us hv x us m (fun _ h => h) (fun x _ => .inl rfl)
    (fun _ _ h => h) (fun r lv a d t h => ⟨d, h, .inl rfl⟩)
  refine ⟨(translate_after_updates c m us hv acc x).1, ?_⟩
  rcases translate_cases c m acc x with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, lv, a, d, t, hw⟩
  · rw [translate_noleaf c _ _ x hc] at h; cases h
  · rw [translate_walkErr c _ _ x hc hw] at h; cases h
  · obtain ⟨d', hw', hd'⟩ := hok r lv a d t hw
    change c.walkFrom (applyUs c.ee m us) x 4 c.startLevel c.tableBase0 {} = _ at hw'
    rcases hd' with rfl | ⟨U, hU, hUa, rfl⟩
    · left
      have ht : translate c (applyUs c.ee m us) acc x = translate c m acc x := by
        unfold translate; rw [hw', hw]
      rw [ht]; exact h
    · right
      have hUu : u = some U := hcons U hU r lv d t (by rw [hUa]; exact hw)
      refine ⟨U, hU, hUu, ?_⟩
      have hu := okResult_update_of_walk c m acc x h hw
      rw [hUu, leafUpdate_eq] at hu
      have hnew : U.new = updVal d c.ha (c.dbmWritable d.toNat && acc.write) := by
        split at hu
        · rw [Option.some.inj hu]
        · cases hu
      have hrd := walkFrom_leaf_read c m x 4 _ _ _ lv a d t (by rw [hw])
      rw [hw] at hrd
      have hal := walkFrom_leaf_aligned c m x 4 _ _ _ lv a d t (tableBase0_aligned c) (by rw [hw])
      let D' := updVal d c.ha (c.dbmWritable d.toNat && acc.write)
      have hR : FlagsOnly (readDesc m c.ee a) D' := by rw [← hrd.2]; exact updVal_flagsOnly _ _ _
      have hAF : (readDesc m c.ee a).toNat.testBit 10 = true → D'.toNat.testBit 10 = true := by
        rw [← hrd.2]; exact updVal_af _ _ _
      have hm' : ∀ y, y % 8 = 0 → readDesc (writeDesc m c.ee a D') c.ee y =
          if y = a then D' else readDesc m c.ee y := by
        intro y hy
        by_cases e : y = a
        · rw [if_pos e, e, readDesc_writeDesc]
        · rw [if_neg e, readDesc_writeDesc_other m c.ee a _ y hal hy e]
      have hwW := walkFrom_stable c m (writeDesc m c.ee a D') x a D' hR hAF hm' 4 _ _ _ r lv a d t
        (tableBase0_aligned c) hw
      simp only [↓reduceIte] at hwW
      have ht : translate c (applyUs c.ee m us) acc x = translate c (writeDesc m c.ee a D') acc x :=
          by
        unfold translate; rw [hw', hwW, hnew]
      rw [ht]
      exact (okResult_sameLeaf_after c m acc x hc hw h).2

/-! ## The plan prefix fold -/

theorem pf_succ (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (M0 : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) :
    pf ee P B M0 (k + 1) = (applyUpdate ee (pf ee P B M0 k) (P k).2).insert (P k).1 (B k) := by
  unfold pf; rw [List.range_succ, List.foldl_append]; rfl

theorem pus_succ (P : Nat → Nat × Option LeafUpdate) (k : Nat) : pus P (k + 1) = pus P k ++ (P
    k).2.toList := by
  unfold pus; rw [List.range_succ, List.filterMap_append]
  congr 1

theorem applyUs_append (ee : Bool) (m : PhysMem) (l1 l2 : List LeafUpdate) :
    applyUs ee m (l1 ++ l2) = applyUs ee (applyUs ee m l1) l2 := by
  unfold applyUs; rw [List.foldl_append]

theorem mem_pus {P : Nat → Nat × Option LeafUpdate} {k : Nat} {U : LeafUpdate} :
    U ∈ pus P k ↔ ∃ i < k, (P i).2 = some U := by
  unfold pus; simp [List.mem_filterMap]

/-- Away from the plan's data PAs, the prefix fold is the old memory with the prefix's leaf updates.
  -/
theorem memOf_pf (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (M0 : Std.ExtHashMap Nat (BitVec 8)) :
    ∀ k y, (∀ i < k, (P i).1 ≠ y) →
      (pf ee P B M0 k).getD y 0 = applyUs ee (fun a => M0.getD a 0) (pus P k) y := by
  intro k
  induction k with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [pf_succ, pus_succ, applyUs_append, Std.ExtHashMap.getD_insert,
      if_neg (by simpa using hy k (by omega))]
    have ih' := ih y (fun i hi => hy i (by omega))
    cases hk : (P k).2 with
    | none => exact ih'
    | some U =>
      rw [show (applyUpdate ee (pf ee P B M0 k) (some U)).getD y 0 =
        writeDesc (fun x => (pf ee P B M0 k).getD x 0) ee U.addr U.new y from congrFun
            (memOf_applyUpdate ee _ U) y]
      show writeDesc (fun x => (pf ee P B M0 k).getD x 0) ee U.addr U.new y =
        applyUs ee (applyUs ee (fun a => M0.getD a 0) (pus P k)) [U] y
      unfold applyUs
      simp only [List.foldl_cons, List.foldl_nil]
      unfold writeDesc
      split
      · rfl
      · exact ih'

/-- Every update of the prefix stays in place in the prefix fold. -/
theorem pf_applied (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (M0 : Std.ExtHashMap Nat (BitVec 8)) (n : Nat)
    (hA : ∀ i < n, ∀ U, (P i).2 = some U → U.addr % 8 = 0)
    (hD : ∀ i < n, ∀ j < n, ∀ U, (P i).2 = some U → ∀ l < 8, (P j).1 ≠ U.addr + l)
    (hU : ∀ i < n, ∀ j < n, ∀ U U', (P i).2 = some U → (P j).2 = some U' → U.addr = U'.addr → U =
        U') :
    ∀ k ≤ n, ∀ i < k, ∀ U, (P i).2 = some U → ∀ l < 8, (pf ee P B M0 k)[U.addr + l]? = some (ub ee U
        l) := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi U hU' l hl
    rw [pf_succ, Std.ExtHashMap.getElem?_insert,
      if_neg (by simpa using hD i (by omega) k (by omega) U hU' l hl)]
    cases hPk : (P k).2 with
    | none =>
      have hik : i < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h
        · subst h; rw [hPk] at hU'; cases hU'
      exact ih (by omega) i hik U hU' l hl
    | some U' =>
      by_cases he : U'.addr = U.addr
      · have : U' = U := hU k (by omega) i (by omega) U' U hPk hU' he
        subst this
        rw [applyUpdate_eq_fold, upd_fold_in _ _ _ _ _ (List.mem_range.mpr hl)]
      · have a1 := hA k (by omega) U' hPk
        have a2 := hA i (by omega) U hU'
        rw [applyUpdate_eq_fold, upd_fold_out _ _ _ _ _ (fun j hj h => he (by
          have := List.mem_range.mp hj; omega))]
        have hik : i < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact h
          · subst h; rw [hPk] at hU'; cases hU'; exact absurd rfl he
        exact ih (by omega) i hik U hU' l hl

theorem applyUpdate_of_applied (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (U : LeafUpdate)
    (h : ∀ l < 8, M[U.addr + l]? = some (ub ee U l)) : applyUpdate ee M (some U) = M := by
  apply Std.ExtHashMap.ext_getElem?
  intro x
  by_cases hx : ∃ j < 8, U.addr + j = x
  · obtain ⟨j, hj, rfl⟩ := hx
    rw [applyUpdate_eq_fold, upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj), h j hj]
  · rw [applyUpdate_eq_fold, upd_fold_out _ _ _ _ _ (fun i hi he =>
      hx ⟨i, List.mem_range.mp hi, he⟩)]

/-! ## One byte of the crossing store, translated after the earlier bytes -/

/-- Two successful translations (same access) through the same leaf carry the same update. -/
theorem upd_of_same_leaf (c : Cfg) (m : PhysMem) (acc : Access) (x y : BitVec 64) {pa pb : Nat}
    {u : Option LeafUpdate} {U : LeafUpdate}
    (hx : okResult (translate c m acc x) = some (pa, u)) (hy : okResult (translate c m acc y) = some
        (pb, some U))
    {r : List Nat} {lv : Nat} {d : BitVec 64} {t : TablePerms}
    (hw : c.walkFrom m x 4 c.startLevel c.tableBase0 {} = (r, .ok (lv, U.addr, d, t))) : u = some U
        := by
  obtain ⟨r2, lv2, d2, t2, hw2⟩ := okResult_update_leaf c m acc y hy
  have e1 := okResult_update_of_walk c m acc x hx hw
  have e2 := okResult_update_of_walk c m acc y hy hw2
  have r1 := walkFrom_leaf_read c m x 4 _ _ _ lv U.addr d t (by rw [hw])
  have r2' := walkFrom_leaf_read c m y 4 _ _ _ lv2 U.addr d2 t2 (by rw [hw2])
  rw [hw] at r1
  rw [hw2] at r2'
  rw [e1, e2, r1.2, r2'.2]

theorem upd_in_reads (c : Cfg) (m : PhysMem) (acc : Access) (x : BitVec 64) {pa : Nat} {U :
    LeafUpdate}
    (h : okResult (translate c m acc x) = some (pa, some U)) : U.addr ∈ (translate c m acc x).reads
        := by
  have ⟨attrs, nG, gp, alts⟩ := UserView.okResult_singleton _ pa (some U) h
  exact (updateIsFlags c m acc x ⟨.ok pa attrs nG gp, some U⟩ U (by
      rw [alts]; exact List.mem_singleton_self _)
    rfl).2.1

theorem valid_pus (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (n : Nat)
    (P : Nat → Nat × Option LeafUpdate)
    (hP : ∀ i < n, okResult (translate c m acc (va + BitVec.ofNat 64 i)) = some (P i)) (k : Nat) (hk
        : k ≤ n) :
    ValidUpdates m c (pus P k) := by
  have src : ∀ U ∈ pus P k, ∃ i < n, okResult (translate c m acc (va + BitVec.ofNat 64 i)) = some
      ((P i).1, some U) :=
    fun U hU => by
      obtain ⟨i, hi, he⟩ := mem_pus.mp hU
      exact ⟨i, by omega, by rw [← he]; exact hP i (by omega)⟩
  refine ⟨fun U hU => ?_, fun U hU U' hU' he => ?_⟩
  · obtain ⟨i, -, h⟩ := src U hU
    exact valid_of_okResult c m acc _ h
  · obtain ⟨i, -, h⟩ := src U hU
    obtain ⟨j, -, h'⟩ := src U' hU'
    obtain ⟨r, lv, d, t, hw⟩ := okResult_update_leaf c m acc _ h
    rw [he] at hw
    exact Option.some.inj (upd_of_same_leaf c m acc _ _ h h' hw)

/-- Byte `k` of the store, translated in the memory left by bytes `0 .. k-1`: same PA, and an update
whose effect
on that memory is the plan's. -/
theorem cross_byte (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (k : Nat) (hk : k < n) (b : Bool) :
    (translate c (fun a => (pf c.ee P B s.mem k).getD a 0) (accessOf acc true) (va + BitVec.ofNat 64
        k)).reads =
        (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads ∧
    ∃ u', okResult (translate c (fun a => (pf c.ee P B s.mem k).getD a 0) (accessOf acc b) (va +
        BitVec.ofNat 64 k)) =
        some ((P k).1, u') ∧
      applyUpdate c.ee (pf c.ee P B s.mem k) u' = applyUpdate c.ee (pf c.ee P B s.mem k) (P k).2 :=
          by
  let acc0 := accessOf acc false
  let x := va + BitVec.ofNat 64 k
  have hv := valid_pus c (memOf s) acc0 va n P hP k (by omega)
  have hPk : okResult (translate c (memOf s) acc0 x) = some ((P k).1, (P k).2) := hP k hk
  have hcons : ∀ U ∈ pus P k, ∀ r lv d t, c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {} =
      (r, .ok (lv, U.addr, d, t)) → (P k).2 = some U := by
    intro U hU r lv d t hw
    obtain ⟨i, hi, he⟩ := mem_pus.mp hU
    have hi' := hP i (by omega)
    rw [show P i = ((P i).1, some U) by rw [← he]] at hi'
    exact upd_of_same_leaf c _ acc0 x _ hPk hi' hw
  obtain ⟨hreads, hres⟩ := translate_after_valid c (memOf s) (pus P k) hv acc0 x hPk hcons
  -- the prefix memory agrees with the updated descriptors on this walk's reads
  have hloc : translate c (fun a => (pf c.ee P B s.mem k).getD a 0) acc0 x =
      translate c (applyUs c.ee (memOf s) (pus P k)) acc0 x := by
    apply readSetLocal
    intro a ha j hj
    rw [hreads, reads_acc_irrel c _ acc0 (accessOf acc true) x rfl] at ha
    exact (memOf_pf c.ee P B s.mem k (a + j) (fun i hi => hD k hk a ha j hj i (by omega))).symm
  have hirr : ∀ r, okResult (translate c (applyUs c.ee (memOf s) (pus P k)) acc0 x) = some r →
      translate c (fun a => (pf c.ee P B s.mem k).getD a 0) (accessOf acc b) x =
        translate c (applyUs c.ee (memOf s) (pus P k)) acc0 x := by
    intro r hr
    rw [← hloc] at hr ⊢
    exact translate_aligned_irrel c _ _ _ _ x r b hr
  refine ⟨by rw [reads_acc_irrel c _ (accessOf acc true) acc0 x rfl, hloc, hreads,
    reads_acc_irrel c _ acc0 (accessOf acc true) x rfl], ?_⟩
  rcases hres with h | ⟨U, hU, hUk, h⟩
  · exact ⟨(P k).2, by rw [hirr _ h]; exact h, rfl⟩
  · refine ⟨none, by rw [hirr _ h]; exact h, ?_⟩
    obtain ⟨i, hi, he⟩ := mem_pus.mp hU
    rw [hUk]
    -- `U` is already in place
    have hA : ∀ i < n, ∀ U, (P i).2 = some U → U.addr % 8 = 0 := fun i hi U hU => by
      have h := hP i hi
      rw [show P i = ((P i).1, some U) by rw [← hU]] at h
      exact (valid_of_okResult c _ _ _ h).1
    have hDu : ∀ i < n, ∀ j < n, ∀ U, (P i).2 = some U → ∀ l < 8, (P j).1 ≠ U.addr + l := fun i hi j
        hj U hU l hl => by
      have h := hP i hi
      rw [show P i = ((P i).1, some U) by rw [← hU]] at h
      have hr := upd_in_reads c _ _ _ h
      rw [reads_acc_irrel c _ acc0 (accessOf acc true) _ rfl] at hr
      exact hD i hi _ hr l hl j hj
    have hUU : ∀ i < n, ∀ j < n, ∀ U U', (P i).2 = some U → (P j).2 = some U' → U.addr = U'.addr → U
        = U' :=
      fun i hi j hj U U' hU hU' he => (valid_pus c (memOf s) acc0 va n P hP n (Nat.le_refl _)).2 U
        (mem_pus.mpr ⟨i, hi, hU⟩) U' (mem_pus.mpr ⟨j, hj, hU'⟩) he
    rw [applyUpdate_of_applied c.ee _ U
      (pf_applied c.ee P B s.mem n hA hDu hUU k (by omega) i hi U he)]
    rfl

/-! ## The model's per-byte path -/

theorem devpage2_run (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_DEVPAGE2 t =
      .ok (if (Sail.Int.toNatChecked v == 0) then Constraint.Constraint_FAULT else
          Constraint.Constraint_NONE)
        (bumpState 1195 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1195 t) 0 1 (bumpState 1195 t) = .ok v
      (bumpState 1195 t) :=
    ⟨_, rfl⟩
  refine ⟨v, ?_⟩
  simp only [ConstrainUnpredictable, C47PickDEVPAGE2, bind_assoc, bind_map_left]
  rw [IsaWitness.Std.Regime.bind_okS (occLabel_run 1195 t), IsaWitness.Std.Regime.bind_okS hv]
  rfl

/-- `runs_forIn_bounds` for a loop over `first .. first + size - 1`. -/
theorem runs_forIn_boundsFrom {β : Type} (first size : Nat) (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b t, Inv i b t →
      Runs (body i b) t (fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t'))
    (init : β) (s : State) (h0 : Inv first init s) {r : IntRange} (hr : r = RangeFold.boundsFrom
        first size) :
    Runs (forIn (m := SailM) r init body) s (fun b t => Inv (first + size) b t) := by
  subst hr
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size) (b :
      β) (t : State)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) % (RangeFold.boundsFrom first
          size).step = 0)
      (hI : Inv start b t) :
      Runs (IntRange.forIn'.loop (RangeFold.boundsFrom first size) (fun i _ b => body i b) b start
          modular) t
        (fun b t => Inv (first + size) b t) := by
    induction remaining generalizing start b t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [RangeFold.mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = first + size := by omega
      subst atEnd
      exact Runs.pure hI
    | succ k ih =>
      have mem : (start : Int) ∈ RangeFold.boundsFrom first size :=
        RangeFold.mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      refine Runs.bind ((hstep start hs (by omega) b t hI).mono fun r t' h => ?_)
      obtain ⟨b', rfl, hI'⟩ := h
      exact ih (start + 1) (by omega) (by omega) b' t' (by simp [RangeFold.boundsFrom]) hI'
  exact aux size first (Nat.le_refl _) rfl init s (by simp [RangeFold.boundsFrom]) h0

theorem pf_isSome (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (M0 : Std.ExtHashMap Nat (BitVec 8)) (x : Nat) (h : (M0.get? x).isSome) :
    ∀ k, ((pf ee P B M0 k).get? x).isSome := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pf_succ]
    have h1 := applyUpdate_isSome ee _ (P k).2 x ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h1 ⊢
    split
    · rfl
    · exact h1

theorem storeBytes_one (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (w : BitVec (8 * 1)) :
    storeBytes M pa w = M.insert pa (w.extractLsb' 0 8) := by
  rw [storeBytes_eq_range]; rfl

/-- One byte of the crossing store, run at the state left by the earlier bytes. -/
theorem cross_byte_run (s : State) (c : Cfg) (acc : AccessDescriptor) (A : StoreAcc acc) (M :
    MemPremises s)
    (va : BitVec 64) (n : Nat) (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (hmm : ∀ i < n, isMMIO (P i).1 = false) (hwr : ∀ i < n, (P i).1 + 1 ≤ 2 ^ 56)
    (k : Nat) (hk : k < n) (b : Bool) (w : BitVec (1 * 8))
    (hw : (Sail.BitVec.castWidth (m := 8 * 1) w).extractLsb' 0 8 = B k)
    (t : State) (ht : t.mem = pf c.ee P B s.mem k) (htr : t.regs = s.regs) :
    Runs (AArch64_MemSingle_set (va + BitVec.ofNat 64 k) 1 acc b w) t
      (fun _ t' =>
          t'.mem = pf c.ee P B s.mem (k + 1) ∧ t'.regs = t.regs ∧ t'.choiceState = t.choiceState ∧
        t'.cycleCount = t.cycleCount ∧ t'.sailOutput = t.sailOutput) := by
  obtain ⟨hreads, u', hok, hupd⟩ := cross_byte s c acc va n P B hP hD k hk b
  have hmemt : memOf t = fun a => (pf c.ee P B s.mem k).getD a 0 := by unfold memOf; rw [ht]
  have It : InScope t (va + BitVec.ofNat 64 k) acc c :=
    inScope_transport (hsame k hk) htr (by rw [hmemt, hreads])
      (fun x hx => by rw [ht]; exact pf_isSome c.ee P B s.mem x hx k)
  have hlse : featureAt t.regs .FEAT_LSE2 = true := by rw [htr]; exact M.lse2
  have hmte : featureAt t.regs .FEAT_MTE2 = false := by rw [htr]; exact M.noMTE2
  have hq1 : inQuantity16 (va + BitVec.ofNat 64 k) 1 := inQuantity16_of (by omega) (by omega)
  rw [← hmemt] at hok
  have ⟨attrs, nG, gp, alts⟩ := UserView.okResult_singleton _ _ _ hok
  have hall : ∀ alt ∈ (translate c (memOf t) (accessOf acc b) (va + BitVec.ofNat 64 k)).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56
          := by
    intro alt halt
    rw [alts, List.mem_singleton] at halt
    subst halt
    exact ⟨_, attrs, nG, gp, rfl, fun i hi => by rw [show i = 0 by omega]; exact hmm k hk, hwr k hk⟩
  unfold AArch64_MemSingle_set
  dsimp only
  refine (storeSingle_run b _ It A hlse hmte (.inl rfl) hq1 hall).mono fun _ t' h => ?_
  obtain ⟨alt, halt, pa, a, g, p, hokA, hregs, hmem, -, -, hc, hy, ho, -⟩ := h
  rw [alts, List.mem_singleton] at halt
  subst halt
  cases hokA
  refine ⟨?_, hregs, hc, hy, ho⟩
  rw [hmem, storeBytes_one, ht, hupd, pf_succ, Sail.BitVec.castWidth_eq]
  congr 1

/-- `Mem_set__2` for a non-pair store that is not aligned and crosses a 16-byte boundary: the first
byte, the
`DEVPAGE2` choice, then bytes `1 .. n-1`, each translated in the memory the earlier bytes left. -/
theorem memSet2_cross_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = false) (hnq : ¬ inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (hB : ∀ j, B j = (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (hmm : ∀ i < n, isMMIO (P i).1 = false) (hwr : ∀ i < n, (P i).1 + 1 ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc false hi v) s
      (fun _ s' =>
          s'.mem = pf c.ee P B s.mem n ∧ s'.regs = s.regs ∧ s'.choiceState = s.choiceState ∧
        s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput) := by
  have hn' : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hA : IsAligned__1 va (n : Int) = false := isAligned1_false va n hn' hal
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_false, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  refine Runs.bind ((unalignedFaults_run I A M Dr).mono fun b t4' h4 => ?_)
  obtain ⟨rfl, f4'⟩ := h4
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have F4' := F4.trans f4'
  obtain ⟨Dr', -, -, -, -, -, -⟩ := F4'.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4' (by rw [Dr']; exact I.execEL0) (by
      rw [Dr']; exact I.aarch64)
    (by rw [Dr']; exact I.noA32) (by rw [Dr']; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4'.regs = false := by rw [Dr']; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4'.trans (frame_bigEndState t4')
  obtain ⟨Er, -, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have hlse5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_LSE2 = true := by
      rw [Er]; exact M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  have hq' : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) =
      false := by
    unfold inQuantity16 at hnq; simpa using hnq
  simp only [hq', Bool.false_eq_true, ↓reduceIte, Bool.false_and, hA]
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl | rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
  have F8 := F5.trans (((f5.trans f6).trans f7).trans f8)
  obtain ⟨Gr, Gm, -, Gc, Gy, Go, -⟩ := F8.trans (Frame.refl _)
  refine Runs.bind ⟨false, t8, by
    simp only [HaveLRCPC3Ext, Bind.bind, EStateM.bind, Exception.isFeatureImplemented_run,
        Pure.pure, EStateM.pure,
      Bool.and_false, Bool.false_and], ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- byte 0
  have R0 := cross_byte_run s c acc A M va n P B hsame hP hD hmm hwr 0 (by omega) false
    (Sail.BitVec.extractLsb v 7 0) (by rw [hB, ← byte_eq v 0]; rfl) t8 (by rw [Gm]; rfl) Gr
  rw [BitVec.add_zero] at R0
  refine Runs.bind (R0.mono fun _ t9 h9 => ?_)
  obtain ⟨m9, r9, c9, y9, o9⟩ := h9
  obtain ⟨dv, hdv⟩ := devpage2_run t9
  refine Runs.bind ⟨_, _, hdv, ?_⟩
  refine Runs.bind (Runs.assert (by split <;> rfl) ?_)
  refine Runs.bind ((runs_forIn_boundsFrom 1 (n - 1) _
    (fun (i : Nat) (_ : Unit) (t : State) => t.mem = pf c.ee P B s.mem i ∧ t.regs = s.regs ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput)
    ?step () (bumpState 1195 t9) ⟨m9, r9.trans Gr, c9.trans Gc, y9.trans Gy, o9.trans Go⟩ ?hr).mono
      fun _ tf hf => Runs.pure ?fin)
  case hr => simp [RangeFold.boundsFrom]; omega
  case fin =>
    rw [show 1 + (n - 1) = n by omega] at hf
    exact hf
  case step =>
    intro i h1 h2 b t hI
    obtain ⟨hm, hr, hc, hy, ho⟩ := hI
    try dsimp only
    simp only [addInt_natCast]
    refine Runs.bind ((cross_byte_run s c acc A M va n P B hsame hP hD hmm hwr i (by omega) _ _
      (by rw [hB]; exact byte_eq v i) t hm hr).mono fun _ t' h => ?_)
    obtain ⟨m', r', c', y', o'⟩ := h
    exact Runs.pure ⟨(), rfl, m', r'.trans hr, c'.trans hc, y'.trans hy, o'.trans ho⟩

theorem isAligned_one (va : BitVec 64) : isAligned va 1 = true := by
    unfold isAligned; simp [Nat.mod_one]

/-- The byte loop preserves all registers, including across page boundaries. -/
theorem storeCross_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hnq : ¬ inQuantity16 va n)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧ s'.regs = s.regs ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput := by
  have hal : isAligned va n = false := by
    cases h : isAligned va n
    · rfl
    · exact absurd (inQuantity16_of_aligned hn h) hnq
  have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases hn with rfl | h
    · rw [isAligned_one] at hal; cases hal
    · exact h
  have hacc : accessOf acc false =
      { fetch := false, read := false, write := true, aligned := false } := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  let P : Nat → Nat × Option LeafUpdate := fun i => plan.getD i (0, none)
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) false = some (P i) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simp only [P, List.getD_eq_getElem?_getD]
    simpa using this
  have hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i))
      = some (P i) := by
    intro i hi
    have h := hpl i hi
    unfold writeAt? at h
    simp only [(hsame i hi).cfg, Option.bind_eq_bind, Option.bind_some] at h
    rw [hacc]; exact h
  have hmemP : ∀ i < n, P i ∈ plan := fun i hi => by
    show plan.getD i (0, none) ∈ plan
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64
      k)).reads, ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j :=
    fun k hk a ha j hj i hi => hdesc k hk c (hsame k hk).cfg a ha j hj (P i) (hmemP i hi)
  let B : Nat → BitVec 8 := fun j => (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8
  obtain ⟨u, s', hrun, hmem', hregs, hc, hy, ho⟩ :=
    memSet2_cross_run hi v I A M hn2 hal hnq hle P B (fun _ => rfl) hsame hP hD
      (fun i hi => hmmio _ (hmemP i hi)) (fun i hi => hwrapP _ (hmemP i hi))
  cases u
  refine ⟨s', hrun, hregs, ?_, hc, hy, ho⟩
  · have hplanEq : plan = (List.range n).map P := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, P, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, Option.getD_some]
    have hz : ((List.range n).map P).zipIdx = (List.range n).map (fun i => (P i, i)) := by
      apply List.ext_getElem <;> simp
    rw [hmem', hplanEq, hz, List.foldl_map]
    unfold pf
    apply foldl_congr_mem
    intro m i _
    simp only [B, castWidth_eq_cast (by omega : n * 8 = 8 * n)]

/-- S2d holds. -/
theorem storeGPRCross_holds : StoreGPRCross := by
  intro s va acc n hi v c plan I A M hn hnq hsame hplan hmmio hwrapP hdesc hle hv
  obtain ⟨s', hrun, hregs, hmem, rest⟩ :=
    storeCross_regs s va acc n hi v c plan I A M hn hnq hsame hplan hmmio hwrapP hdesc hle hv
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, hmem, rest⟩
  intro l
  have h := CallFootprintFrames.memSet2_outside va n acc false hi v s
  rw [hrun] at h
  exact congrFun h l

end IsaWitness.Std.Mem.Store
