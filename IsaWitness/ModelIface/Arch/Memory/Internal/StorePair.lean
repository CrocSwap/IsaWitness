module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof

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

/-! # Store package S2b: pair stores (`STP`) aligned to the half size -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

theorem okResult_none_of {r : Result} (h : ∀ a ∈ r.alts, ∀ pa x y z, a.outcome ≠ .ok pa x y z) :
    okResult r = none := by
  unfold okResult
  split
  · next pa _ _ _ u heq =>
    exact absurd rfl (h _ (by rw [heq]; exact List.mem_singleton_self _) pa _ _ _)
  · rfl

/-- A successful translation does not depend on the access's alignment flag: the alignment check
only faults on
Device memory, and an unaligned Device access has no successful result. -/
theorem translate_aligned_irrel (c : Cfg) (m : PhysMem) (f r w : Bool) (va : BitVec 64)
    (x : Nat × Option LeafUpdate) (b : Bool)
    (h : okResult (translate c m { fetch := f, read := r, write := w, aligned := false } va) = some
        x) :
    translate c m { fetch := f, read := r, write := w, aligned := b } va =
      translate c m { fetch := f, read := r, write := w, aligned := false } va := by
  have hv : c.vaOutOfRange { fetch := f, read := r, write := w, aligned := b } va =
      c.vaOutOfRange { fetch := f, read := r, write := w, aligned := false } va := rfl
  have ha : ∀ dn, c.attrs { fetch := f, read := r, write := w, aligned := b } dn =
      c.attrs { fetch := f, read := r, write := w, aligned := false } dn := fun _ => rfl
  unfold translate at h ⊢
  rw [hv]
  simp only [ha]
  split
  · rfl
  · rename_i hif
    rw [if_neg hif] at h
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at h ⊢
    obtain ⟨reads, w'⟩ := W
    cases w' with
    | error e => rfl
    | ok q =>
      obtain ⟨level, a, d, t⟩ := q
      dsimp only at h ⊢
      by_cases hd : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
          d.toNat).device) = true
      · exfalso
        have hd' : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
            d.toNat).device &&
            !false) = true := by simpa using hd
        rw [if_pos hd', okResult_none_of] at h
        · exact absurd h (by simp)
        · intro al hal pa x y z he
          simp only [List.mem_flatMap, List.mem_map] at hal
          obtain ⟨af, -, db, -, rfl⟩ := hal
          cases he
      · have h1 : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
          d.toNat).device &&
            !false) = false := by simpa using hd
        have h2 : (!f && (c.attrs { fetch := f, read := r, write := w, aligned := false }
            d.toNat).device &&
            !b) = false := by
          revert hd; cases f <;> cases b <;> simp
        rw [h1, h2]

theorem ediv2 (x : Int) : x.ediv 2 = x / 2 := rfl

theorem addInt_nat_toNat {w : Nat} (x : BitVec w) (k : Nat) (h : x.toNat + k < 2 ^ w) :
    (Sail.BitVec.addInt x (k : Int)).toNat = x.toNat + k := by
  unfold Sail.BitVec.addInt
  rw [BitVec.toNat_add]
  rw [show (BitVec.ofInt w (k : Int)).toNat = k by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by
        exact_mod_cast (show k < 2 ^ w by omega))]; rfl]
  exact Nat.mod_eq_of_lt h

theorem byte_extract {w : Nat} (v : BitVec w) (H L j : Nat) (hj : 8 * j + 8 ≤ H - L + 1) :
    (Sail.BitVec.extractLsb v H L).extractLsb' (8 * j) 8 = v.extractLsb' (L + 8 * j) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Sail.BitVec.extractLsb,
      BitVec.extractLsb_toNat]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 8
  · have : 8 * j + k < H - L + 1 := by omega
    simp [hk, this, Nat.add_assoc]
  · simp [hk]

theorem storeBytes_split (m : Std.ExtHashMap Nat (BitVec 8)) (pa h n : Nat) (hn : n = h + h)
    (lo hi : BitVec (8 * h)) (v : BitVec (8 * n))
    (hlo : ∀ j < h, lo.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8)
    (hhi : ∀ j < h, hi.extractLsb' (8 * j) 8 = v.extractLsb' (8 * (h + j)) 8) :
    storeBytes (storeBytes m pa lo) (pa + h) hi = storeBytes m pa v := by
  subst hn
  unfold storeBytes
  rw [ofFn_eq_range_map h (fun j => (pa + j, lo.extractLsb' (8 * j) 8)),
    ofFn_eq_range_map h (fun j => (pa + h + j, hi.extractLsb' (8 * j) 8)),
    ofFn_eq_range_map (h + h) (fun j => (pa + j, v.extractLsb' (8 * j) 8)),
    List.range_add, List.map_append, List.foldl_append, List.map_map]
  have e1 : (List.range h).map (fun j => (pa + j, lo.extractLsb' (8 * j) 8)) =
      (List.range h).map (fun j => (pa + j, v.extractLsb' (8 * j) 8)) :=
    List.map_congr_left fun j hj => by rw [hlo j (List.mem_range.mp hj)]
  rw [e1]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply]
  rw [hhi j (List.mem_range.mp hj), Nat.add_assoc]

theorem FrameOk.undefBV (l : ChoiceLabel) (k : Nat) : FrameOk (undefined_bitvector_at l k : SailM
    (BitVec k)) := by
  unfold undefined_bitvector_at; frame_tac

theorem storePair_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn8 : n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true true v) s
      (fun _ s' => PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee n
                     (Sail.BitVec.castWidth v) s') := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  unfold AArch64_MemSingle_set__1
  refine Runs.bind (Runs.assert ?_ ?_)
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.ofOk (v := true) (by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, Mlse2]) ?_)
  simp only [↓reduceIte]
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert h16 (Runs.pure (Runs.assert hq ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false) (by
      unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, Mmte2]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddress I A.kindT true (n : Int)).mono fun ad u h => ?_)
  obtain ⟨alt, halt, evs, hag, hupd, hacc⟩ := h
  obtain ⟨pa, a, g, p, hok, hmm, hwrap⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and, if_false]
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc true) va) s = s := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.gpr with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hlb] at hupd
  obtain ⟨Ur, Um, Ue, Uc, Uy, Uo, Ut⟩ := hupd
  have hu : u.regs = s.regs := Ur
  have hmte : featureAt u.regs .FEAT_MTE2 = false := by rw [hu]; exact Mmte2
  have hspe : Register.SPESampleInFlight.get u.regs = false := by rw [hu]; exact I.noSPE
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hmm' : ∀ i < n, (pa + i) >>> 16 ≠ GIC_BASE.toNat ∧ (pa + i) >>> 16 ≠ UART_BASE.toNat := by
    intro i hi
    have := hmm i hi
    unfold isMMIO at this
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact this
  have hGB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat =
      GIC_BASE.toNat := by decide
  have hUB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
      UART_BASE.toNat := by
    decide
  have h0 := hmm' 0 hn1
  rw [Nat.add_zero, ← hpa] at h0
  have hG' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (by rw [hGB]; exact h0.1)
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (by rw [hUB]; exact h0.2)
  refine Runs.ite (fun _ => ?_) (fun _ => ?_) <;>
  · refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
      (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, hmte]) (Runs.pure ?_)))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.ofOk (v := false) (by
        simp only [PreSail.readReg]; exact congrArg (fun b => EStateM.Result.ok b u) hspe) ?_)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
      Runs.frameOk (FrameOk.undefPMRS _) fun _ t2 f2 => ?_))
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
      Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
    simp only [A.plain.1, A.plain.2.1, A.plain.2.2.1, A.plain.2.2.2.1, A.plain.2.2.2.2.1,
        Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    refine Runs.bind (Runs.ite (fun _ => Runs.pure ?T) (fun _ => Runs.pure ?F))
    case T =>
      simp only [↓reduceIte]
      refine Runs.bind ((physMemWrite_run ad n acc _ t4 ?_ ?_).mono fun st t5 h5 => ?_)
      · rw [hG', Bool.and_false]
      · exact hU'
      obtain ⟨hf2, hm5, hr5, hc5, hy5, ho5, ht5, -⟩ := h5
      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f1.trans f2).trans f3).trans f4
      exact Runs.pure ⟨alt, halt, pa, a, g, p, hok, hr5.trans (Fr.trans Ur), by
          rw [hm5, Fm, Um, hpa],
        hc5.trans (Fc.trans Uc), hy5.trans (Fy.trans Uy), ho5.trans (Fo.trans Uo), ht5.trans
            (Ft.trans Ut)⟩
    case F =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f1.trans f2).trans f3).trans f4
      have hKn : Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
        simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
      refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> rfl) ?_)
      refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
        runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
      refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
        runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
      obtain ⟨Gr, Gm, -, Gc, Gy, Go, Gt⟩ := ((f5.trans f6).trans f7).trans f8
      refine Runs.bind ((physMemWrite_run ad _ acc _ t8 ?G1 hU').mono fun st t9 h9 => ?_)
      case G1 => rw [hG', Bool.and_false]
      obtain ⟨hf9, hm9, hr9, hc9, hy9, ho9, ht9, -⟩ := h9
      simp only [hf9, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hpa2 : (Sail.BitVec.addInt ad.paddress.address (Int.toNatChecked ((n : Int).ediv 2) :
          Int)).toNat =
          ad.paddress.address.toNat + Int.toNatChecked ((n : Int).ediv 2) :=
        addInt_nat_toNat _ _ (by rw [hpa, hKn]; omega)
      have hmK := hmm' (Int.toNatChecked ((n : Int).ediv 2)) (by rw [hKn]; omega)
      rw [← hpa] at hmK
      refine Runs.bind ((physMemWrite_run _ _ acc _ t9 ?G2 ?U2).mono fun st' t10 h10 => ?_)
      case G2 => dsimp only; rw [slice_ne _ _ (by rw [hGB, hpa2]; exact hmK.1), Bool.and_false]
      case U2 => dsimp only; exact slice_ne _ _ (by rw [hUB, hpa2]; exact hmK.2)
      obtain ⟨hf10, hm10, hr10, hc10, hy10, ho10, ht10, -⟩ := h10
      simp only [hf10, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ⟨alt, halt, pa, a, g, p, hok, hr10.trans (hr9.trans (Gr.trans (Fr.trans
          Ur))), ?_,
        hc10.trans (hc9.trans (Gc.trans (Fc.trans Uc))), hy10.trans (hy9.trans (Gy.trans (Fy.trans
            Uy))),
        ho10.trans (ho9.trans (Go.trans (Fo.trans Uo))), ht10.trans (ht9.trans (Gt.trans (Ft.trans
            Ut)))⟩
      rw [hm10, hm9, Gm, Fm, Um]
      dsimp only
      rw [hpa2, hpa]
      refine storeBytes_split _ pa _ n (by rw [hKn]; omega) _ _ _ (fun j hj => ?_) (fun j hj => ?_)
      · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
          extractLsb'_castWidth (Nat.mul_comm _ _)]
        · congr 1
          simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
        all_goals simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢; omega
      · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
          extractLsb'_castWidth (Nat.mul_comm _ _)]
        · congr 1
          simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
        all_goals simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢; omega

theorem PairPost.before {s t s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (8 * n)}
    (F : Frame s t) (h : PairPost t r ee n v s') : PairPost s r ee n v s' := by
  obtain ⟨Fr, Fm, -, Fc, Fy, Fo, Ft⟩ := F
  obtain ⟨alt, halt, pa, a, g, p, hok, h1, h2, h5, h6, h7, h8⟩ := h
  rw [Fm] at h2
  exact ⟨alt, halt, pa, a, g, p, hok, h1.trans Fr, h2, h5.trans Fc, h6.trans Fy, h7.trans Fo,
      h8.trans Ft⟩

/-- `Mem_set__2` for a pair store aligned to its half size and inside one 16-byte quantity: one
single access
with `ispair` (S1's path, with the two halves written separately on non-write-back memory). -/
theorem memSet2_pairQ_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : va.toNat % (n / 2) = 0) (hq : inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc true hi v) s
      (fun _ s' => PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast (by
                     omega) v) s') := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hKn : Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hA : IsAligned__1 va ((Int.toNatChecked ((n : Int).ediv 2) : Nat) : Int) = true := by
    rw [hKn]; exact isAligned1_of va (n / 2) (by omega) hal2
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [↓reduceIte, hA, Bool.not_true, Bool.false_eq_true, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4 (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4.trans (frame_bigEndState t4)
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4) = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_LSE2 = true := by rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_MTE2 = false := by
      rw [Er]; exact M.noMTE2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn8 with rfl | rfl <;> rfl
  have hsz : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn8 with rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    have hq' := hq
    unfold inQuantity16 at hq'
    simp only [hq', ↓reduceIte]
    refine Runs.bind (Runs.assert hsz ?_)
    have hall5 : ∀ alt ∈ (translate c (memOf (LdstKit.bigEndState t4)) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    refine (storePair_run _ I5 A hlse5 hmte5 hn8 hq hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact PairPost.before F5 h

theorem alignBits16_toNat (x : BitVec 64) : (Align_bits x 16).toNat = x.toNat / 16 * 16 := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hlt := x.isLt
  split
  · rename_i hc
    exfalso
    have : ¬ ((x.toNat : Int) < 0) := by omega
    simp_all
  · have hm : ((x.toNat : Int) / 16 * 16 % 2 ^ (BitVec.length x + 1)) = (x.toNat : Int) / 16 * 16 :=
      Int.emod_eq_of_lt (by omega) (by show (x.toNat : Int) / 16 * 16 < 2 ^ (64 + 1); omega)
    rw [hm]
    omega

theorem inQuantity16_toNat {va : BitVec 64} {n : Nat} (h : inQuantity16 va n) (hn : 1 ≤ n) (hn16 : n
    ≤ 16) :
    va.toNat % 16 + n ≤ 16 := by
  unfold inQuantity16 at h
  have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [alignBits16_toNat, alignBits16_toNat] at h'
  have hA : (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat = (va.toNat + n + (2 ^ 64 - 1)) % 2
      ^ 64 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    simp [BitVec.toNat_add, BitVec.toNat_sub]
    omega
  rw [hA] at h'
  have := va.isLt
  omega

theorem subInt_addInt_toNat (va : BitVec 64) (n : Nat) :
    (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat = (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 :=
        by
  unfold Sail.BitVec.subInt Sail.BitVec.addInt
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem inQuantity16_of {va : BitVec 64} {n : Nat} (h : va.toNat % 16 + n ≤ 16) (hn : 1 ≤ n) :
    inQuantity16 va n := by
  unfold inQuantity16
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [alignBits16_toNat, alignBits16_toNat, subInt_addInt_toNat]
  have := va.isLt
  omega

/-- `Mem_set__2` for a pair store aligned to its half size that crosses a 16-byte boundary: two
half-size single
accesses, low half first (`highestAddressfirst = false`). The second half's scope and translation
after the first
half's store are the caller's (`second`). -/
theorem memSet2_pairX_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : va.toNat % (n / 2) = 0) (hnq : ¬ inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧
        pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56)
    (second : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      InScope t1 (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int)) acc c ∧
      ∀ alt ∈ (translate c (memOf t1) (accessOf acc true) (Sail.BitVec.addInt va (Int.toNatChecked
          ((n : Int).ediv 2) : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧
          pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc true false v) s
      (fun _ s' => ∃ (LO HI : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
        (∀ j < (Int.toNatChecked ((n : Int).ediv 2)), LO.extractLsb' (8 * j) 8 = (BitVec.cast (by
            omega) v : BitVec (8 * n)).extractLsb' (8 * j) 8) ∧
        (∀ j < (Int.toNatChecked ((n : Int).ediv 2)), HI.extractLsb' (8 * j) 8 =
          (BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * ((Int.toNatChecked ((n :
              Int).ediv 2)) + j)) 8) ∧
        StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
            Int).ediv 2)) LO t1 ∧
        StorePost t1 (translate c (memOf t1) (accessOf acc true) (Sail.BitVec.addInt va
            (Int.toNatChecked ((n : Int).ediv 2) : Int))) c.ee
          (Int.toNatChecked ((n : Int).ediv 2)) HI s') := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hA : IsAligned__1 va (((Int.toNatChecked ((n : Int).ediv 2)) : Nat) : Int) = true := by
    rw [hKn]; exact isAligned1_of va (n / 2) (by omega) hal2
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [↓reduceIte, hA, Bool.not_true, Bool.false_eq_true, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4 (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4.trans (frame_bigEndState t4)
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4) = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_LSE2 = true := by rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_MTE2 = false := by
      rw [Er]; exact M.noMTE2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn8 with rfl | rfl <;> rfl
  have hsz : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn8 with rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    have hq' : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) =
        false := by
      unfold inQuantity16 at hnq; simpa using hnq
    simp only [hq', Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    have hnK : (Int.toNatChecked ((n : Int).ediv 2)) = 1 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 2
        ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 4 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 8 ∨
        (Int.toNatChecked ((n : Int).ediv 2)) = 16 := by rw [hKn]; omega
    refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> decide) ?_)
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
      runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
      runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
    have F8 := F5.trans (((f5.trans f6).trans f7).trans f8)
    obtain ⟨Gr, Gm, -, -, -, -, -⟩ := F8.trans (Frame.refl _)
    refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> decide) ?_)
    refine Runs.bind (Runs.bind (Runs.ofOk (v := featureAt t8.regs .FEAT_LRCPC3)
      (by unfold HaveLRCPC3Ext; rw [Exception.isFeatureImplemented_run]) (Runs.pure ?_)))
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> decide) ?_)
    have I8 := inScope_same_regs_mem I Gr Gm
    have hmem8 : memOf t8 = memOf s := by unfold memOf; rw [Gm]
    have hlse8 : featureAt t8.regs .FEAT_LSE2 = true := by rw [Gr]; exact M.lse2
    have hmte8 : featureAt t8.regs .FEAT_MTE2 = false := by rw [Gr]; exact M.noMTE2
    have hq1 : inQuantity16 va (Int.toNatChecked ((n : Int).ediv 2)) := by
      apply inQuantity16_of _ (by rw [hKn]; omega)
      rw [hKn]; rcases hn8 with rfl | rfl <;> omega
    have hall8 : ∀ alt ∈ (translate c (memOf t8) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧
          pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
      rw [hmem8]; exact hall
    refine Runs.bind ((storeSingle_run true _ I8 A hlse8 hmte8 hnK hq1 hall8).mono fun _ t9 h9 =>
        ?_)
    rw [hmem8] at h9
    have P1 := StorePost.before F8 h9
    obtain ⟨I9, hall9⟩ := second _ t9 P1
    have hr9 : t9.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := P1; exact h
    have hlse9 : featureAt t9.regs .FEAT_LSE2 = true := by rw [hr9]; exact M.lse2
    have hmte9 : featureAt t9.regs .FEAT_MTE2 = false := by rw [hr9]; exact M.noMTE2
    have hq2 : inQuantity16 (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int))
        (Int.toNatChecked ((n : Int).ediv 2)) := by
      apply inQuantity16_of _ (by rw [hKn]; omega)
      have ht : (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int)).toNat =
          (va.toNat + (Int.toNatChecked ((n : Int).ediv 2))) % 2 ^ 64 := by
        unfold Sail.BitVec.addInt
        rw [BitVec.toNat_add, show (BitVec.ofInt 64 (((Int.toNatChecked ((n : Int).ediv 2)) : Nat) :
            Int)).toNat = (Int.toNatChecked ((n : Int).ediv 2)) by
          rw [BitVec.toNat_ofInt, hKn]; rcases hn8 with rfl | rfl <;> rfl]
      rw [ht, hKn]
      rcases hn8 with rfl | rfl <;> omega
    refine (storeSingle_run true _ I9 A hlse9 hmte9 hnK hq2 hall9).mono fun _ s' h => ?_
    refine ⟨_, _, t9, fun j hj => ?_, fun j hj => ?_, P1, h⟩
    · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
        extractLsb'_cast]
      · congr 1
        simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
      all_goals simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢; omega
    · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
        extractLsb'_cast]
      · congr 1
        simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
      all_goals simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢; omega
/-- A byte inside the 16-byte quantity of `va` is in `va`'s page and VA half. -/
theorem block_div16 (x i P : Nat) (hP : 16 ∣ P) (h : x % 16 + i < 16) : (x + i) / P = x / P := by
  obtain ⟨Q, rfl⟩ := hP
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem dvd16_pow (k : Nat) (hk : 4 ≤ k) : 16 ∣ 2 ^ k := by
  have := Nat.pow_dvd_pow 2 hk; simpa using this

theorem laneQ_toNat (va : BitVec 64) (i : Nat) (h : va.toNat % 16 + i < 16) :
    (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  have := va.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem laneQ_cfg (s : State) (va : BitVec 64) (i : Nat) (h : va.toNat % 16 + i < 16) :
    cfgAt s (va + BitVec.ofNat 64 i) = cfgAt s va := by
  apply UserView.cfgAt_sameVARange
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, laneQ_toNat va i h]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [block_div16 _ _ _ (dvd16_pow 55 (by decide)) h]

/-- `translateLane` for the bytes of an access inside one 16-byte quantity. -/
theorem translateLaneQ (s : State) (va : BitVec 64)
    (c : Cfg) (ac : Access) (config : cfgAt s va = some c) (pa : Nat)
    (u : Option LeafUpdate) (ok : okResult (translate c (memOf s) ac va) = some (pa, u)) (i : Nat)
    (hi : va.toNat % 16 + i < 16) :
    cfgAt s (va + BitVec.ofNat 64 i) = some c ∧
      okResult (translate c (memOf s) ac (va + BitVec.ofNat 64 i)) = some (pa + i, u) := by
  let lane := va + BitVec.ofNat 64 i
  let bits := granuleBits c.tgx
  have laneNat : lane.toNat = va.toNat + i := laneQ_toNat va i hi
  have wide : 4 ≤ bits := Nat.le_trans (by decide : 4 ≤ 12) (granuleBits_ge c.tgx)
  have samePage : va.toNat >>> bits = lane.toNat >>> bits := by
    rw [laneNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      block_div16 _ _ _ (dvd16_pow bits wide) hi]
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa u ok
  have uniform := (pageUniform c (memOf s) ac va lane (cfgAt_wf config) samePage).2.2.2
  change (translate c (memOf s) ac lane).alts.map (pageAlt' bits) =
    (translate c (memOf s) ac va).alts.map (pageAlt' bits) at uniform
  rw [alternatives] at uniform
  obtain ⟨p, alts, page⟩ := pageAlt'_singleton bits _ pa attrs nG gp u uniform
  have off := offsetKept c (memOf s) ac va ⟨.ok pa attrs nG gp, u⟩ pa attrs nG gp
    (by rw [alternatives]; exact List.mem_singleton_self _) rfl
  have laneOff := offsetKept c (memOf s) ac lane ⟨.ok p attrs nG gp, u⟩ p attrs nG gp
    (by rw [alts]; exact List.mem_singleton_self _) rfl
  have phys : p = pa + i := by
    change pa % (2 ^ bits) = va.toNat % (2 ^ bits) at off
    change p % (2 ^ bits) = lane.toNat % (2 ^ bits) at laneOff
    simp only [Nat.shiftRight_eq_div_pow] at page samePage
    have e0 := Nat.div_add_mod va.toNat (2 ^ bits)
    have e1 := Nat.div_add_mod lane.toNat (2 ^ bits)
    have e2 := Nat.div_add_mod pa (2 ^ bits)
    have e3 := Nat.div_add_mod p (2 ^ bits)
    rw [← samePage] at e1
    rw [page] at e3
    rw [← off] at e0
    rw [← laneOff, laneNat] at e1
    omega
  refine ⟨(laneQ_cfg s va i hi).trans config, ?_⟩
  change okResult (translate c (memOf s) ac lane) = _
  simp only [okResult, alts, phys]

/-- `StoreGPR` for a pair store (`STP`) aligned to its half size inside one 16-byte quantity. -/
theorem storeGPR_pairQ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hq : inQuantity16 va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hal2' : va.toNat % (n / 2) = 0 := by unfold isAligned at hal2; simpa using hal2
  have hn1 : 0 < n := by omega
  have hQ := inQuantity16_toNat hq (by omega) (by omega)
  unfold writePlan at hplan
  generalize hb : isAligned va n = b at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) b = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have hp0 := hpl 0 hn1
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  have ht : translate c (memOf s) (accessOf acc true) va =
      translate c (memOf s) { fetch := false, read := false, write := true, aligned := b } va := by
    rw [hacc]
    cases b with
    | false => exact translate_aligned_irrel _ _ _ _ _ _ _ true hp0
    | true => rfl
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 hp0
  have hget : ∀ i < n, plan.getD i (0, none) = (pa0 + i, u0) := by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLaneQ s va c _ I.cfg pa0 u0 hp0 i (by omega)
    have h := hpl i hi
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hplanEq : plan = (List.range n).map (fun i => (pa0 + i, u0)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have e : plan.getD i (0, none) = plan[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [← e, hget i (by omega)]
      simp
  have hmemP : ∀ i < n, (pa0 + i, u0) ∈ plan := by
    intro i hi; rw [hplanEq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          := by
    intro alt halt
    rw [ht, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_pairQ_run hi v I A M hn8 hal2' hq hle hall
  cases u
  obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, hc, hy, ho, -⟩ := post
  rw [ht, alternatives, List.mem_singleton] at halt
  subst halt
  cases hok
  have hout : ∀ i < n, UserView.OutsideLeafWrite u0 (pa0 + i) := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s)
        { fetch := false, read := false, write := true, aligned := b } va _ uu
      (by rw [alternatives]; exact List.mem_singleton_self _) huu).2.1
    have hd := hdesc 0 hn1 c (by
        rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact I.cfg)
      uu.addr (by rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va, ht]; exact hin) j hj
      (pa0 + i, u0) (hmemP i hi)
    exact hd heq.symm
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc true hi v s
    rw [hrun] at h
    exact congrFun h l
  · rw [hmem, hplanEq]
    exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

/-! ## The second half's walk after the first half's leaf update -/

/-- A walk reaching leaf `a` with descriptor `d`, re-run after `d` is updated (AF/DBM) in memory,
reads the same
descriptors and succeeds at the same PA with no further update. -/
theorem okResult_sameLeaf_after (c : Cfg) (m : PhysMem) (acc : Access) (va2 : BitVec 64) {r2 : List
    Nat}
    {level2 a : Nat} {d : BitVec 64} {t2 : TablePerms}
    (hc2 : ¬(c.epd || c.vaOutOfRange acc va2 || c.e0pd) = true)
    (hw2 : c.walkFrom m va2 4 c.startLevel c.tableBase0 {} = (r2, .ok (level2, a, d, t2)))
    {pa2 : Nat} {u2 : Option LeafUpdate} (h2 : okResult (translate c m acc va2) = some (pa2, u2)) :
    (translate c (writeDesc m c.ee a (updVal d c.ha (c.dbmWritable d.toNat && acc.write))) acc
        va2).reads =
        (translate c m acc va2).reads ∧
      okResult (translate c (writeDesc m c.ee a (updVal d c.ha (c.dbmWritable d.toNat &&
          acc.write))) acc va2) =
        some (pa2, none) := by
  have hrd := walkFrom_leaf_read c m va2 4 _ _ _ level2 a d t2 (by rw [hw2])
  rw [hw2] at hrd
  have ha8 := walkFrom_leaf_aligned c m va2 4 _ _ _ level2 a d t2 (tableBase0_aligned c) (by
      rw [hw2])
  obtain ⟨al, pf, idv, afw, dbw, hal, hpf, hidv, -, hdbw, he⟩ := translate_ok_shape c m acc va2 hc2
      hw2
  rw [← hdbw]
  have hm' : ∀ x, x % 8 = 0 → readDesc (writeDesc m c.ee a (updVal d c.ha dbw)) c.ee x =
      if x = a then updVal d c.ha dbw else readDesc m c.ee x := by
    intro x hx
    by_cases e : x = a
    · rw [if_pos e, e, readDesc_writeDesc]
    · rw [if_neg e, readDesc_writeDesc_other m c.ee a _ x ha8 hx e]
  have hw2' := walkFrom_stable c m (writeDesc m c.ee a (updVal d c.ha dbw)) va2 a (updVal d c.ha
      dbw)
    (by rw [← hrd.2]; exact updVal_flagsOnly d c.ha dbw) (by
        rw [← hrd.2]; exact updVal_af d c.ha dbw)
    hm' 4 _ _ _ r2 level2 a d t2 (tableBase0_aligned c) hw2
  rw [if_pos rfl] at hw2'
  have hfl := updVal_flagsOnly d c.ha dbw
  have h7 : c.dbmWritable d.toNat = true ∨ (updVal d c.ha dbw).toNat.testBit 7 = d.toNat.testBit 7
      := by
    cases hdb : dbw
    · exact .inr (updVal_bit7 d c.ha)
    · left; rw [hdbw] at hdb; simp only [Bool.and_eq_true] at hdb; exact hdb.1
  have hat := hfl.attrs (c := c) acc
  have hp := hfl.el0Perms h7 t2
  have hdbm : c.dbmWritable (updVal d c.ha dbw).toNat = c.dbmWritable d.toNat := by
    unfold Cfg.dbmWritable; rw [hfl 51 (by omega) (by omega)]
  obtain ⟨al', pf', idv', afw', dbw', hal', hpf', hidv', -, hdbw', he'⟩ :=
    translate_ok_shape c (writeDesc m c.ee a (updVal d c.ha dbw)) acc va2 hc2 hw2'
  simp only [hat, hp] at hal' hpf' hidv'
  rw [hdbm, ← hdbw] at hdbw'
  obtain rfl : al' = al := hal'.trans hal.symm
  obtain rfl : pf' = pf := hpf'.trans hpf.symm
  obtain rfl : idv' = idv := hidv'.trans hidv.symm
  subst hdbw'
  rw [he] at h2
  rw [he', he]
  refine ⟨rfl, ?_⟩
  have hout : c.outputAddr level2 (c.leafBase level2 (updVal d c.ha dbw').toNat) (updVal d c.ha
      dbw').toNat va2 =
      c.outputAddr level2 (c.leafBase level2 d.toNat) d.toNat va2 := hfl.outputAddr level2 va2
  have hnone : leafUpdate a (updVal d c.ha dbw') c.ha dbw' = none := by
    simp only [leafUpdate_eq, updVal_idem, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases al' <;> cases idv' <;> cases pf' <;> cases afw <;> cases afw' <;> cases dbw' <;>
    simp only [okResult, fAlts, okAltOf, hout, hnone, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_nil,
      beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_false, reduceCtorEq,
          Option.some.injEq,
      Prod.mk.injEq, and_true] at h2 ⊢ <;>
    first | assumption | exact h2.1 | trivial | (cases h2)

/-- A translation after another access's leaf update (written to memory): it reads the same
descriptors and
either is unchanged, or shares that leaf, whose update it was, and now succeeds with no update. -/
theorem translate_after_update (c : Cfg) (m : PhysMem) (acc : Access) (va va2 : BitVec 64) {alt :
    Alt}
    {U : LeafUpdate} {pa : Nat} {a' : Attrs} {nG gp : Bool}
    (hmem : alt ∈ (translate c m acc va).alts) (hout : alt.outcome = .ok pa a' nG gp) (hupd :
        alt.update = some U)
    {pa2 : Nat} {u2 : Option LeafUpdate} (h2 : okResult (translate c m acc va2) = some (pa2, u2)) :
    (translate c (writeDesc m c.ee U.addr U.new) acc va2).reads = (translate c m acc va2).reads ∧
      (okResult (translate c (writeDesc m c.ee U.addr U.new) acc va2) = some (pa2, u2) ∨
        (u2 = some U ∧ okResult (translate c (writeDesc m c.ee U.addr U.new) acc va2) = some (pa2,
            none))) := by
  obtain ⟨r, level, a, d, t, hc, hw, rfl⟩ := ok_alt_src hmem hout
  have hrd := walkFrom_leaf_read c m va 4 _ _ _ level a d t (by rw [hw])
  rw [hw] at hrd
  have ha8 := walkFrom_leaf_aligned c m va 4 _ _ _ level a d t (tableBase0_aligned c) (by rw [hw])
  simp only [okAltOf, leafUpdate_eq] at hupd
  split at hupd
  · rename_i hne
    simp only [Option.some.injEq] at hupd
    subst hupd
    simp only
    obtain ⟨attrs2, nG2, gp2, alts2⟩ := UserView.okResult_singleton _ pa2 u2 h2
    obtain ⟨r2, level2, a2, d2, t2, hc2, hw2, he2⟩ :=
      ok_alt_src (alt := ⟨.ok pa2 attrs2 nG2 gp2, u2⟩) (by
          rw [alts2]; exact List.mem_singleton_self _) rfl
    have hrd2 := walkFrom_leaf_read c m va2 4 _ _ _ level2 a2 d2 t2 (by rw [hw2])
    rw [hw2] at hrd2
    by_cases e : a2 = a
    · subst e
      have hd : d2 = d := hrd2.2.trans hrd.2.symm
      subst hd
      obtain ⟨h1, h2'⟩ := okResult_sameLeaf_after c m acc va2 hc2 hw2 h2
      refine ⟨h1, .inr ⟨?_, h2'⟩⟩
      have hu := congrArg Alt.update he2
      simp only [okAltOf] at hu
      rw [hu, leafUpdate_eq, if_pos hne]
    · have hm' : ∀ x, x % 8 = 0 → readDesc (writeDesc m c.ee a (updVal d c.ha (c.dbmWritable d.toNat
        && acc.write)))
          c.ee x = if x = a then updVal d c.ha (c.dbmWritable d.toNat && acc.write) else
              readDesc m c.ee x := by
        intro x hx
        by_cases e' : x = a
        · rw [if_pos e', e', readDesc_writeDesc]
        · rw [if_neg e', readDesc_writeDesc_other m c.ee a _ x ha8 hx e']
      have hw2' := walkFrom_stable c m _ va2 a _
        (by rw [← hrd.2]; exact updVal_flagsOnly d c.ha _) (by
            rw [← hrd.2]; exact updVal_af d c.ha _)
        hm' 4 _ _ _ r2 level2 a2 d2 t2 (tableBase0_aligned c) hw2
      rw [if_neg e] at hw2'
      have ht : translate c (writeDesc m c.ee a (updVal d c.ha (c.dbmWritable d.toNat &&
          acc.write))) acc va2 =
          translate c m acc va2 := by
        unfold translate
        rw [hw2', hw2]
      exact ⟨by rw [ht], .inl (by rw [ht]; exact h2)⟩
  · cases hupd

theorem memOf_applyUpdate (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (U : LeafUpdate) :
    (fun x => (applyUpdate ee M (some U)).getD x 0) = writeDesc (fun x => M.getD x 0) ee U.addr
        U.new := by
  funext x
  unfold writeDesc
  split
  · rename_i hx
    obtain ⟨j, hj, rfl⟩ : ∃ j < 8, x = U.addr + j := ⟨x - U.addr, by omega, by omega⟩
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, applyUpdate_eq_fold,
      upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj), Option.getD_some]
    unfold ub
    simp only [Nat.add_sub_cancel_left]
  · rename_i hx
    dsimp only
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
        applyUpdate_eq_fold,
      upd_fold_out _ _ _ _ _ (fun i hi he => hx ⟨by omega, by have := List.mem_range.mp hi; omega⟩)]

/-! ## Pair stores crossing a 16-byte boundary -/

theorem runVal_regs {α : Type} {q : SailM α} {s t : State}
    (det : DetH q q s Eq) (regs : t.regs = s.regs) : runVal q t = runVal q s := by
  rcases det t s regs rfl with ⟨a, u, b, v, p, q, _, _, rfl⟩ | ⟨_, _, _, _, p, q⟩ <;>
    simp only [runVal, p, q]

/-- `InScope` after a memory change that keeps the walk's reads and every present byte. -/
theorem inScope_transport {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = s.regs)
    (reads : (translate c (memOf t) (accessOf acc true) va).reads =
      (translate c (memOf s) (accessOf acc true) va).reads)
    (hsome : ∀ x, (s.mem.get? x).isSome → (t.mem.get? x).isSome) : InScope t va acc c := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  -- v10 Translate.Internal.L2.S1Top.s1en_det and L2.TopFrame.{css_det, gde_det, halt_det},
  -- local here: their modules are in the Translate L2 cone (not landed)
  have s1en_det (r : Regime) (hr : isV1Regime r = true) (a : AccessType) (s0 : State) :
      DetH (AArch64_S1Enabled r a) (AArch64_S1Enabled r a) s0 (fun x y => x = y) := by
    cases r <;> simp [isV1Regime] at hr <;> (unfold AArch64_S1Enabled; det_tac)
  have css_det (s0 : State) :
      DetH (CurrentSecurityState ()) (CurrentSecurityState ()) s0 (fun a b => a = b) := by
    unfold CurrentSecurityState; det_tac
  have gde_det (s0 : State) : DetH (AArch64_GenerateDebugExceptions ())
      (AArch64_GenerateDebugExceptions ()) s0 (fun a b => a = b) := by
    unfold AArch64_GenerateDebugExceptions; det_tac
  have halt_det (s0 : State) : DetH (HaltOnBreakpointOrWatchpoint ())
      (HaltOnBreakpointOrWatchpoint ()) s0 (fun a b => a = b) := by
    unfold HaltOnBreakpointOrWatchpoint; det_tac
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by
      have e1 := runVal_regs (gde_det s) regs
      have e2 := runVal_regs (halt_det s) regs
      simpa only [regs, e1, e2] using scope.debugQuiet
    descMem := ?_ }
  intro a ha i hi
  rw [reads] at ha
  obtain ⟨h1, h2, h3⟩ := scope.descMem a ha i hi
  exact ⟨hsome _ h1, h2, h3⟩

theorem foldl_insert_isSome {α : Type} (l : List α) (k : α → Nat) (w : α → BitVec 8)
    (M : Std.ExtHashMap Nat (BitVec 8)) (x : Nat) (h : (M.get? x).isSome) :
    ((l.foldl (fun m a => m.insert (k a) (w a)) M).get? x).isSome := by
  induction l generalizing M with
  | nil => exact h
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
    split <;> simp_all

theorem foldl_insert_out {α : Type} (l : List α) (k : α → Nat) (w : α → BitVec 8)
    (M : Std.ExtHashMap Nat (BitVec 8)) (x : Nat) (h : ∀ a ∈ l, k a ≠ x) :
    (l.foldl (fun m a => m.insert (k a) (w a)) M)[x]? = M[x]? := by
  induction l generalizing M with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb)), Std.ExtHashMap.getElem?_insert]
    simp [h a List.mem_cons_self]

theorem storeBytes_eq_range {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec (8
    * n)) :
    storeBytes M pa v = (List.range n).foldl (fun m j =>
        m.insert (pa + j) (v.extractLsb' (8 * j) 8)) M := by
  unfold storeBytes
  rw [ofFn_eq_range_map n (fun j => (pa + j, v.extractLsb' (8 * j) 8)), List.foldl_map]

theorem applyUpdate_isSome (ee : Bool) (M : Std.ExtHashMap Nat (BitVec 8)) (u : Option LeafUpdate)
    (x : Nat)
    (h : (M.get? x).isSome) : ((applyUpdate ee M u).get? x).isSome := by
  cases u with
  | none => exact h
  | some U =>
      rw [applyUpdate_eq_fold]; exact foldl_insert_isSome _ (fun i => U.addr + i) (ub ee U) M x h

theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih _ (fun b x hx => h b x (List.mem_cons_of_mem _ hx))

/-- One translation's segment of a write plan, starting at plan index `st`. -/
theorem planFoldOff (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (u : Option
    LeafUpdate)
    (k st : Nat) (hk : 1 ≤ k) (f : Nat → BitVec 8) (hout : ∀ i < k, UserView.OutsideLeafWrite u (pa
        + i)) :
    (((List.range k).map (fun i => (pa + i, u))).zipIdx st).foldl
        (fun m (p : (Nat × Option LeafUpdate) × Nat) =>
            (applyUpdate ee m p.1.2).insert p.1.1 (f p.2)) m =
      (List.range k).foldl (fun m i => m.insert (pa + i) (f (st + i))) (applyUpdate ee m u) := by
  have hz : ((List.range k).map (fun i => (pa + i, u))).zipIdx st =
      (List.range k).map (fun i => ((pa + i, u), st + i)) := by
    apply List.ext_getElem <;> simp
  rw [hz, List.foldl_map]
  have key : ∀ j, j + 1 ≤ k →
      (List.range (j + 1)).foldl (fun m i => (applyUpdate ee m u).insert (pa + i) (f (st + i))) m =
        (List.range (j + 1)).foldl (fun m i => m.insert (pa + i) (f (st + i))) (applyUpdate ee m u)
            := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons,
        List.foldl_nil, ih (by omega), applyUpdate_inserts_comm _ _ _ _ _ _ (fun i hi =>
            hout i (by omega)),
        applyUpdate_idem]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact key j (Nat.le_refl _)

theorem addInt_natCast (va : BitVec 64) (k : Nat) :
    Sail.BitVec.addInt va (k : Int) = va + BitVec.ofNat 64 k := by
  unfold Sail.BitVec.addInt; rw [BitVec.ofInt_natCast]

theorem storeBytes_getElem?_out {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec
    (8 * n))
    (x : Nat) (h : ∀ i < n, pa + i ≠ x) : (storeBytes M pa v)[x]? = M[x]? := by
  rw [storeBytes_eq_range]
  exact foldl_insert_out (List.range n) (fun j => pa + j) (fun j => v.extractLsb' (8 * j) 8) M x
    (fun j hj => h j (List.mem_range.mp hj))

theorem lane_add (va : BitVec 64) (a b : Nat) :
    va + BitVec.ofNat 64 (a + b) = va + BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- `StoreGPR` for a pair store (`STP`, low half first) aligned to its half size that crosses a
16-byte boundary,
e.g. `stp x1, x2, [x0, #8]` with `x0` 16-aligned. Every byte is under `va`'s configuration. -/
theorem storeGPR_pairX (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hnq : ¬ inQuantity16 va n)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true false v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hal2' : va.toNat % (Int.toNatChecked ((n : Int).ediv 2)) = 0 := by
      rw [hKn]; unfold isAligned at hal2; simpa using hal2
  have hn1 : 0 < n := by omega
  have hKlt : (Int.toNatChecked ((n : Int).ediv 2)) < n := by rw [hKn]; omega
  have hK1 : 1 ≤ (Int.toNatChecked ((n : Int).ediv 2)) := by rw [hKn]; omega
  have hnK : (Int.toNatChecked ((n : Int).ediv 2)) = 1 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 2 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 4 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 8 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 16 := by rw [hKn]; omega
  have hnKK : n = (Int.toNatChecked ((n : Int).ediv 2)) + (Int.toNatChecked ((n : Int).ediv 2)) :=
      by rw [hKn]; omega
  have h0 : va + BitVec.ofNat 64 0 = va := BitVec.add_zero va
  unfold writePlan at hplan
  generalize hb : isAligned va n = b at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) b = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have bridge : ∀ x pa u,
      okResult (translate c (memOf s) { fetch := false, read := false, write := true, aligned := b }
          x) =
        some (pa, u) → okResult (translate c (memOf s) (accessOf acc true) x) = some (pa, u) := by
    intro x pa u h
    rw [hacc]
    cases b with
    | false => rw [translate_aligned_irrel _ _ _ _ _ _ _ true h]; exact h
    | true => exact h
  -- byte 0
  have hp0 := hpl 0 hn1
  rw [h0] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  -- byte K
  have I2 := hsame (Int.toNatChecked ((n : Int).ediv 2)) hKlt
  have hpK := hpl (Int.toNatChecked ((n : Int).ediv 2)) hKlt
  unfold writeAt? at hpK
  simp only [I2.cfg, Option.bind_eq_bind, Option.bind_some] at hpK
  cases hqK : plan.getD (Int.toNatChecked ((n : Int).ediv 2)) (0, none) with
  | mk pa1 u1 =>
  rw [hqK] at hpK
  have hp0' := bridge va pa0 u0 hp0
  have hpK' := bridge (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) pa1 u1 hpK
  have ⟨attrs0, nG0, gp0, alts0⟩ := UserView.okResult_singleton _ pa0 u0 hp0'
  have ⟨attrs1, nG1, gp1, alts1⟩ := UserView.okResult_singleton _ pa1 u1 hpK'
  -- the plan
  have hva2 : (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))).toNat % (Int.toNatChecked
      ((n : Int).ediv 2)) = 0 := by
    show (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))).toNat % (Int.toNatChecked ((n
        : Int).ediv 2)) = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := va.isLt
    rw [hKn] at hal2' ⊢
    rcases hn8 with rfl | rfl <;> omega
  have hget0 : ∀ i < (Int.toNatChecked ((n : Int).ediv 2)), plan.getD i (0, none) = (pa0 + i, u0) :=
      by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLane hnK s va c _ I.cfg hal2' pa0 u0 hp0 i hi
    have h := hpl i (by omega)
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hget1 : ∀ j < (Int.toNatChecked ((n : Int).ediv 2)), plan.getD ((Int.toNatChecked ((n :
      Int).ediv 2)) + j) (0, none) = (pa1 + j, u1) := by
    intro j hj
    obtain ⟨cfgi, oki⟩ := translateLane hnK s (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
        Int).ediv 2))) c _ I2.cfg hva2 pa1 u1 hpK j hj
    have h := hpl ((Int.toNatChecked ((n : Int).ediv 2)) + j) (by omega)
    rw [lane_add] at h
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hplanEq : plan = (List.range (Int.toNatChecked ((n : Int).ediv 2))).map (fun i =>
      (pa0 + i, u0)) ++
      (List.range (Int.toNatChecked ((n : Int).ediv 2))).map (fun j => (pa1 + j, u1)) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_map, List.length_range, hlen]; omega
    · intro i h1 h2
      have e : plan.getD i (0, none) = plan[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [← e]
      by_cases hi : i < (Int.toNatChecked ((n : Int).ediv 2))
      · rw [hget0 i hi, List.getElem_append_left (by simpa using hi)]
        simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = (Int.toNatChecked ((n : Int).ediv 2)) + j := ⟨i -
          (Int.toNatChecked ((n : Int).ediv 2)), by omega⟩
        rw [hget1 j (by omega), List.getElem_append_right (by simp)]
        simp
  have hmem0 : ∀ i < (Int.toNatChecked ((n : Int).ediv 2)), (pa0 + i, u0) ∈ plan := by
    intro i hi; rw [hplanEq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr
        hi, rfl⟩)
  have hmem1 : ∀ j < (Int.toNatChecked ((n : Int).ediv 2)), (pa1 + j, u1) ∈ plan := by
    intro j hj; rw [hplanEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr
        hj, rfl⟩)
  -- leaf updates lie outside the data bytes
  have hout0 : ∀ i < (Int.toNatChecked ((n : Int).ediv 2)), UserView.OutsideLeafWrite u0 (pa0 + i)
      := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s) _ va _ uu (by
        rw [alts0]; exact List.mem_singleton_self _) huu).2.1
    exact hdesc 0 hn1 c (by rw [h0]; exact I.cfg) uu.addr (by rw [h0]; exact hin) j hj (pa0 + i, u0)
      (hmem0 i hi) heq.symm
  have hout1 : ∀ j < (Int.toNatChecked ((n : Int).ediv 2)), UserView.OutsideLeafWrite u1 (pa1 + j)
      := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s) _ (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv
        2))) _ uu (by rw [alts1]; exact List.mem_singleton_self _) huu).2.1
    exact hdesc (Int.toNatChecked ((n : Int).ediv 2)) hKlt c I2.cfg uu.addr hin j hj (pa1 + i, u1)
        (hmem1 i hi) heq.symm
  -- the second half's translation after the first half's store
  have key : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      t1.regs = s.regs ∧ t1.mem = storeBytes (applyUpdate c.ee s.mem u0) pa0 LO ∧
      (translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
          Int).ediv 2)))).reads =
        (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
            Int).ediv 2)))).reads ∧
      ∃ u1', okResult (translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64
          (Int.toNatChecked ((n : Int).ediv 2)))) = some (pa1, u1') ∧
        (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
    intro LO t1 P1
    obtain ⟨alt, halt, pa, a, g, p, hok, hr, hm, -, -, -, -, -⟩ := P1
    rw [alts0, List.mem_singleton] at halt
    subst halt
    cases hok
    -- memory with only the first half's leaf update
    have hB : (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc true) (va +
        BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))).reads =
          (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
              Int).ediv 2)))).reads ∧
        ∃ u1', okResult (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc
            true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))) =
          some (pa1, u1') ∧ (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
      cases hu0 : u0 with
      | none => exact ⟨rfl, u1, hpK', .inl rfl⟩
      | some U =>
        rw [memOf_applyUpdate]
        obtain ⟨hr2, hk2⟩ := translate_after_update c (memOf s) (accessOf acc true) va (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))
          (alt := ⟨.ok pa0 attrs0 nG0 gp0, u0⟩) (by rw [alts0]; exact List.mem_singleton_self _) rfl
              hu0 hpK'
        refine ⟨hr2, ?_⟩
        rcases hk2 with hk2 | ⟨hu1, hk2⟩
        · exact ⟨u1, hk2, .inl rfl⟩
        · exact ⟨none, hk2, .inr ⟨rfl, hu1⟩⟩
    obtain ⟨hBr, u1', hBok, hBu⟩ := hB
    -- the data bytes are outside the second walk's reads
    have hA : translate c (memOf t1) (accessOf acc true) (va + BitVec.ofNat 64 (Int.toNatChecked ((n
        : Int).ediv 2))) =
        translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc true) (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) := by
      apply readSetLocal
      intro a ha j hj
      rw [hBr] at ha
      show (applyUpdate c.ee s.mem u0).getD (a + j) 0 = t1.mem.getD (a + j) 0
      rw [hm, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
        storeBytes_getElem?_out]
      intro i hi he
      exact hdesc (Int.toNatChecked ((n : Int).ediv 2)) hKlt c I2.cfg a ha j hj (pa0 + i, u0) (hmem0
          i hi) he
    exact ⟨hr, hm, by rw [hA, hBr], u1', by rw [hA]; exact hBok, hBu⟩
  have hall1 : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧ pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    intro alt halt
    rw [alts0, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs0, nG0, gp0, rfl, fun i hi => hmmio (pa0 + i, u0) (hmem0 i hi), ?_⟩
    have := hwrapP (pa0 + ((Int.toNatChecked ((n : Int).ediv 2)) - 1), u0) (hmem0 ((Int.toNatChecked
        ((n : Int).ediv 2)) - 1) (by omega))
    simp only at this
    omega
  have hadd : Sail.BitVec.addInt va ((Int.toNatChecked ((n : Int).ediv 2)) : Int) = (va +
      BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) := addInt_natCast va (Int.toNatChecked
      ((n : Int).ediv 2))
  have second : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      InScope t1 (Sail.BitVec.addInt va ((Int.toNatChecked ((n : Int).ediv 2)) : Int)) acc c ∧
      ∀ alt ∈ (translate c (memOf t1) (accessOf acc true) (Sail.BitVec.addInt va ((Int.toNatChecked
          ((n : Int).ediv 2)) : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧ pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    intro LO t1 P1
    obtain ⟨hr, hm, hrd, u1', hok, -⟩ := key LO t1 P1
    rw [hadd]
    refine ⟨inScope_transport I2 hr hrd (fun x hx => ?_), ?_⟩
    · rw [hm, storeBytes]
      exact foldl_insert_isSome _ (fun (p : Nat × BitVec 8) => p.1) (fun p => p.2) _ x
        (applyUpdate_isSome _ _ _ x hx)
    · have ⟨attrs2, nG2, gp2, alts2⟩ := UserView.okResult_singleton _ pa1 u1' hok
      intro alt halt
      rw [alts2, List.mem_singleton] at halt
      subst halt
      refine ⟨pa1, attrs2, nG2, gp2, rfl, fun i hi => hmmio (pa1 + i, u1) (hmem1 i hi), ?_⟩
      have := hwrapP (pa1 + ((Int.toNatChecked ((n : Int).ediv 2)) - 1), u1) (hmem1
          ((Int.toNatChecked ((n : Int).ediv 2)) - 1) (by omega))
      simp only at this
      omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_pairX_run v I A M hn8 (by rw [← hKn]; exact hal2') hnq hle
      hall1 second
  cases u
  obtain ⟨LO, HI, t1, hlo, hhi, P1, P2⟩ := post
  obtain ⟨hr1, hm1, -, u1', hok1, hu1'⟩ := key LO t1 P1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hc1, hy1, ho1, -⟩ := P1
  obtain ⟨alt2, halt2, pa2, a2, g2, p2, hok2, hr2, hm2, -, -, hc2, hy2, ho2, -⟩ := P2
  rw [hadd] at halt2
  have ⟨attrs2, nG2, gp2, alts2⟩ := UserView.okResult_singleton _ pa1 u1' hok1
  rw [alts2, List.mem_singleton] at halt2
  subst halt2
  cases hok2
  refine ⟨s', hrun, ?_, by rw [hr2, hr1], fun x => cfgAt_regs_only s s' x (hr2.trans hr1), ?_,
    hc2.trans hc1, hy2.trans hy1, ho2.trans ho1⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc true false v s
    rw [hrun] at h
    exact congrFun h l
  · -- memory
    have hfix : applyUpdate c.ee t1.mem u1' = applyUpdate c.ee t1.mem u1 := by
      rcases hu1' with rfl | ⟨rfl, rfl⟩
      · rfl
      · rw [hm1, storeBytes_eq_range, ← applyUpdate_inserts_comm _ _ _ _ _ _ hout0,
          applyUpdate_idem]
        rfl
    rw [hm2]
    simp only
    rw [hfix, hm1, hplanEq, List.zipIdx_append, List.foldl_append,
      planFoldOff _ _ _ _ _ _ hK1 (fun i =>
          (BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8) hout0,
      planFoldOff _ _ _ _ _ _ hK1 (fun i =>
          (BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8) hout1,
      storeBytes_eq_range, storeBytes_eq_range, List.length_map, List.length_range]
    have eLo : (List.range (Int.toNatChecked ((n : Int).ediv 2))).foldl
          (fun (m : Std.ExtHashMap Nat (BitVec 8)) j =>
              m.insert (pa0 + j) (LO.extractLsb' (8 * j) 8))
          (applyUpdate c.ee s.mem u0) =
        (List.range (Int.toNatChecked ((n : Int).ediv 2))).foldl (fun (m : Std.ExtHashMap Nat
            (BitVec 8)) i =>
          m.insert (pa0 + i) ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * (0 + i))
              8))
          (applyUpdate c.ee s.mem u0) :=
      foldl_congr_mem _ _ _ _ (fun b i hi => by rw [hlo i (List.mem_range.mp hi), Nat.zero_add])
    have eHi : ∀ init : Std.ExtHashMap Nat (BitVec 8), (List.range (Int.toNatChecked ((n : Int).ediv
        2))).foldl
          (fun (m : Std.ExtHashMap Nat (BitVec 8)) j =>
              m.insert (pa1 + j) (HI.extractLsb' (8 * j) 8)) init =
        (List.range (Int.toNatChecked ((n : Int).ediv 2))).foldl (fun (m : Std.ExtHashMap Nat
            (BitVec 8)) i =>
          m.insert (pa1 + i) ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * (0 +
              (Int.toNatChecked ((n : Int).ediv 2)) + i)) 8))
          init :=
      fun init =>
          foldl_congr_mem _ _ _ _ (fun b j hj => by rw [hhi j (List.mem_range.mp hj), Nat.zero_add])
    rw [eLo, eHi]

/-- S2b for pair stores: `StoreGPR` for an `STP` (low half first) aligned to its half size, whether
or not it
crosses a 16-byte boundary. -/
theorem storeGPR_pair (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true false v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  by_cases hq : inQuantity16 va n
  · exact storeGPR_pairQ s va acc n false v c plan I A M hn8 hal2 hq hplan hmmio hwrapP hdesc hle
  · exact storeGPR_pairX s va acc n v c plan I A M hn8 hal2 hq hsame hplan hmmio hwrapP hdesc hle

/-- An `n`-aligned access of at most 16 bytes lies in one 16-byte quantity. -/
theorem inQuantity16_of_aligned {va : BitVec 64} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n =
    16)
    (hal : isAligned va n = true) : inQuantity16 va n := by
  have h : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  apply inQuantity16_of _ (by omega)
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> omega

end IsaWitness.Std.Mem.Store
