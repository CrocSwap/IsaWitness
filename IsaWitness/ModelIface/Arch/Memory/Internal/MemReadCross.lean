/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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

/-! # Load: `Mem_read__2` per-byte path (not aligned, crossing a 16-byte boundary) -/

namespace IsaWitness.Std.Mem.Store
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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- Byte `j` of a byte-lane update at lane `i`. -/
theorem updateSubrange_byte {w : Nat} (x : BitVec w) (i j : Nat) (y : BitVec (8 * i + 7 - 8 * i +
    1))
    (hi : 8 * i + 8 ≤ w) (hj : 8 * j + 8 ≤ w) :
    (Sail.BitVec.updateSubrange x (8 * i + 7) (8 * i) y).extractLsb' (8 * j) 8 =
      if j = i then (BitVec.cast (by omega) y : BitVec 8) else x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hkw : 8 * j + k < w := by omega
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  have hkw' : k < w := by omega
  split
  · subst_vars
    have e6 : decide (k < w) = true := decide_eq_true hkw'
    have e1 : decide (8 * j + k < 8 * j) = false := decide_eq_false (by omega)
    have e2 : decide (k < 8 * j + 7 - 8 * j + 1) = true := decide_eq_true (by omega)
    have e3 : decide (8 * j + k < w) = true := decide_eq_true hkw
    have e4 : decide (8 * j + k - 8 * j < 8 * j + 7 - 8 * j + 1) = true := decide_eq_true (by omega)
    have e5 : 8 * j + k - 8 * j = k := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
          BitVec.getLsbD_cast, hk,
      decide_true, Bool.true_and, e1, e3, e4, e5, Bool.not_false, Bool.not_true, Bool.false_or,
          Bool.or_false,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, e2, e6]
  · rename_i hne
    have e3 : decide (8 * j + k < w) = true := decide_eq_true hkw
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk, decide_true,
          Bool.true_and, e3]
    rcases Nat.lt_or_ge (8 * j + k) (8 * i) with h2 | h2
    · have e1 : decide (8 * j + k < 8 * i) = true := decide_eq_true h2
      simp only [e1, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and,
          Bool.true_and,
        Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_true]
    · have e1 : decide (8 * j + k < 8 * i) = false := decide_eq_false (by omega)
      have e4 : decide (8 * j + k - 8 * i < 8 * i + 7 - 8 * i + 1) = false := decide_eq_false (by
          omega)
      have e6 : y.getLsbD (8 * j + k - 8 * i) = false := BitVec.getLsbD_of_ge y _ (by omega)
      simp only [e1, e4, e6, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or,
          Bool.and_false,
        Bool.false_and, Bool.true_and, Bool.or_true, Bool.true_or, Bool.and_true]

/-- In a read plan the data bytes are outside every leaf update, so `pf` with the original bytes
  keeps them. -/
theorem pf_keeps (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (M0 : Std.ExtHashMap Nat (BitVec
    8)) (n : Nat)
    (hout : ∀ i < n, ∀ j < n, UserView.OutsideLeafWrite (P j).2 (P i).1)
    (hpres : ∀ i < n, (M0[(P i).1]?).isSome) :
    ∀ k ≤ n, ∀ i < n, (pf ee P (fun j => M0.getD (P j).1 0) M0 k)[(P i).1]? = M0[(P i).1]? := by
  intro k
  induction k with
  | zero => intro _ i _; rfl
  | succ k ih =>
    intro hk i hi
    rw [pf_succ, Std.ExtHashMap.getElem?_insert]
    split
    · rename_i heq
      have he : (P k).1 = (P i).1 := by simpa using heq
      rw [← he]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres k (by omega))
      rw [hb, Std.ExtHashMap.getD_eq_getD_getElem?, hb]; rfl
    · rw [UserView.applyUpdate_get?_outside _ _ _ _ (hout i hi k (by omega)), ih (by omega) i hi]

/-- Reading byte `k` leaves `pf (k+1)`: its insert writes back the byte already there. -/
theorem pf_succ_read (ee : Bool) (P : Nat → Nat × Option LeafUpdate) (M0 : Std.ExtHashMap Nat
    (BitVec 8)) (n : Nat)
    (hout : ∀ i < n, ∀ j < n, UserView.OutsideLeafWrite (P j).2 (P i).1)
    (hpres : ∀ i < n, (M0[(P i).1]?).isSome) (k : Nat) (hk : k < n) :
    pf ee P (fun j => M0.getD (P j).1 0) M0 (k + 1) =
      applyUpdate ee (pf ee P (fun j => M0.getD (P j).1 0) M0 k) (P k).2 := by
  rw [pf_succ]
  apply Std.ExtHashMap.ext_getElem?
  intro y
  rw [Std.ExtHashMap.getElem?_insert]
  split
  · rename_i heq
    have he : (P k).1 = y := by simpa using heq
    subst he
    rw [UserView.applyUpdate_get?_outside _ _ _ _ (hout k hk k hk), pf_keeps ee P M0 n hout hpres k
        (by omega) k hk]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres k hk)
    rw [hb, Std.ExtHashMap.getD_eq_getD_getElem?, hb]; rfl
  · rfl

theorem memPremises_regs {s t : State} (M : MemPremises s) (h0 : s.regs.PSTATE.EL = 0#2) (htr :
    t.regs = s.regs) :
    MemPremises t :=
  ⟨by rw [htr]; exact M.lse2, by rw [htr]; exact M.noMTE2,
    by rw [runVal_regs (alignmentEnforced_det s h0) htr]; exact M.noAlignCheck⟩

/-- One byte of the per-byte read path: from `pf k` (reads so far, as no-op inserts), reading byte
`k` returns the
original data byte and leaves `pf (k+1)`. -/
theorem cross_read_byte_run (s : State) (c : Cfg) (acc : AccessDescriptor) (A : DataLoadAcc acc) (M
    : MemPremises s)
    (hord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (va : BitVec 64) (n : Nat) (P : Nat → Nat × Option LeafUpdate)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (hmm : ∀ i < n, isMMIO (P i).1 = false) (hwr : ∀ i < n, (P i).1 + 1 ≤ 2 ^ 56)
    (hout : ∀ i < n, ∀ j < n, UserView.OutsideLeafWrite (P j).2 (P i).1)
    (hpres : ∀ i < n, (s.mem[(P i).1]?).isSome)
    (k : Nat) (hk : k < n) (b : Bool)
    (t : State) (ht : t.mem = pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem k) (htr : t.regs =
        s.regs) :
    Runs (AArch64_MemSingle_read (va + BitVec.ofNat 64 k) 1 acc b) t
      (fun w t' => w.extractLsb' 0 8 = s.mem.getD (P k).1 0 ∧
        t'.mem = pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem (k + 1) ∧ t'.regs = t.regs ∧
        t'.choiceState = t.choiceState ∧ t'.cycleCount = t.cycleCount ∧ t'.sailOutput =
            t.sailOutput) := by
  obtain ⟨hreads, u', hok, hupd⟩ := cross_byte s c acc va n P (fun j => s.mem.getD (P j).1 0) hP hD
      k hk b
  have hmemt : memOf t = fun a => (pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem k).getD a 0 := by
    unfold memOf; rw [ht]
  have It : InScope t (va + BitVec.ofNat 64 k) acc c :=
    inScope_transport (hsame k hk) htr (by rw [hmemt, hreads])
      (fun x hx => by rw [ht]; exact pf_isSome c.ee P _ s.mem x hx k)
  have Mt := memPremises_regs M (hsame 0 (by omega)).execEL0 htr
  have hq1 : inQuantity16 (va + BitVec.ofNat 64 k) 1 := inQuantity16_of (by omega) (by omega)
  rw [← hmemt] at hok
  have ⟨attrs, nG, gp, alts⟩ := UserView.okResult_singleton _ _ _ hok
  have hkeep : (applyUpdate c.ee t.mem u')[(P k).1]? = s.mem[(P k).1]? := by
    rw [ht, hupd, UserView.applyUpdate_get?_outside _ _ _ _ (hout k hk k hk),
      pf_keeps c.ee P s.mem n hout hpres k (by omega) k hk]
  have hall : ∀ alt ∈ (translate c (memOf t) (accessOf acc b) (va + BitVec.ofNat 64 k)).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56
          ∧
        (∀ i < 1, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) := by
    intro alt halt
    rw [alts, List.mem_singleton] at halt
    subst halt
    refine ⟨_, attrs, nG, gp, rfl, fun i hi => by rw [show i = 0 by omega]; exact hmm k hk, hwr k
        hk,
      fun i hi => ?_⟩
    rw [show i = 0 by omega, Nat.add_zero]
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    rw [hkeep]; exact hpres k hk
  unfold AArch64_MemSingle_read
  dsimp only
  refine runs_map ((readSingleChunk_run b false It A Mt (.inl rfl) (fun h => by cases h) hq1 hall
    (fun h => by rw [hord] at h; cases h)).mono fun w t' h => ?_)
  obtain ⟨alt, halt, pa, a, g, p, hokA, hregs, hmem, hbytes, hc, hy, ho, -⟩ := h
  rw [alts, List.mem_singleton] at halt
  subst halt
  cases hokA
  refine ⟨?_, ?_, hregs, hc, hy, ho⟩
  · have h0 := hbytes 0 (by omega)
    simp only [Std.ExtHashMap.get?_eq_getElem?, Nat.add_zero, Nat.mul_zero] at h0
    rw [hkeep] at h0
    rw [Sail.BitVec.castWidth_eq, Std.ExtHashMap.getD_eq_getD_getElem?, h0]
    rfl
  · rw [hmem, ht, hupd, ← pf_succ_read c.ee P s.mem n hout hpres k hk]

theorem updateSubrange_byte' {w : Nat} (x : BitVec w) (hi lo i j : Nat) (y : BitVec (hi - lo + 1))
    (hhi : hi = 8 * i + 7) (hlo : lo = 8 * i) (hiw : 8 * i + 8 ≤ w) (hj : 8 * j + 8 ≤ w) :
    (Sail.BitVec.updateSubrange x hi lo y).extractLsb' (8 * j) 8 =
      if j = i then (BitVec.cast (by omega) y : BitVec 8) else x.extractLsb' (8 * j) 8 := by
  subst hhi hlo
  exact updateSubrange_byte x i j y hiw hj

theorem cast_byte {a b : Nat} (h : a = b) (w : BitVec (1 * 8)) (h' : b = 8) :
    (BitVec.cast h' (BitVec.cast h (Sail.BitVec.castWidth (m := a) w)) : BitVec 8) = w.extractLsb' 0
        8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  subst h' h
  first
    | simp [BitVec.castWidth, BitVec.getLsbD_extractLsb', hk]
    | simp [Sail.BitVec.castWidth, BitVec.getLsbD_extractLsb', hk]
    | (rw [Sail.BitVec.castWidth_eq]; simp [BitVec.getLsbD_extractLsb', hk])

theorem cast_ex {a : Nat} (h : a = 8) (w : BitVec a) : (BitVec.cast h w : BitVec 8) = w.extractLsb'
    0 8 := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_extractLsb', hk]

theorem cast1_byte {a : Nat} (h : a = 8) (w : BitVec (1 * 8)) :
    (BitVec.cast h (Sail.BitVec.castWidth (m := a) w) : BitVec 8) = w.extractLsb' 0 8 := by
  rw [cast_ex, extractLsb'_castWidth (by omega)]

theorem toNatChecked_lane (i : Nat) : Sail.Int.toNatChecked (8 * (i : Int) + 7) = 8 * i + 7 := by
  rw [Int.toNatChecked_of_nonneg _ (by omega)]; omega

theorem toNatChecked_lane0 (i : Nat) : Sail.Int.toNatChecked (8 * (i : Int)) = 8 * i := by
  rw [Int.toNatChecked_of_nonneg _ (by omega)]; omega

theorem DataLoadAcc.be {acc : AccessDescriptor} (A : DataLoadAcc acc) :
    BigEndian acc.acctype = BigEndian .AccessType_GPR := by
  rcases A.data with h | h <;> rw [h]
  rfl

theorem unalignedFaultsL_run {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int} {c :
    Cfg}
    (I : InScope s va acc c) (A : DataLoadAcc acc) (hord : (acc.acqsc || acc.acqpc || acc.relsc) =
        false)
    (M : MemPremises s) (hu : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u') := by
  simp only [Bool.or_eq_false_iff] at hord
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck hu fun u1
      f1 => ?_)
  have hg : (acc.acctype == AccessType.AccessType_GCS) = false := by
      rcases A.data with h | h <;> rw [h] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hg, A.plain.1, A.plain.2.1, A.plain.2.2, hord.1.1,
      hord.1.2, hord.2,
    I.plain.2.2.2.1, Bool.or_false]
  exact Runs.pure ⟨rfl, f1⟩

theorem memRead2_cross_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (ispair : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (hord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hn : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hA : IsAligned__1 va (if ispair = true then
        ((Sail.Int.toNatChecked ((n : Int).ediv 2) : Nat) : Int)
      else (n : Int)) = false)
    (hnq : ¬ inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (P : Nat → Nat × Option LeafUpdate)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (hmm : ∀ i < n, isMMIO (P i).1 = false) (hwr : ∀ i < n, (P i).1 + 1 ≤ 2 ^ 56)
    (hout : ∀ i < n, ∀ j < n, UserView.OutsideLeafWrite (P j).2 (P i).1)
    (hpres : ∀ i < n, (s.mem[(P i).1]?).isSome) :
    Runs (Mem_read__2 va n acc ispair false) s
      (fun v s' => (∀ j < n, (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8 =
                     s.mem.getD (P j).1 0) ∧
        s'.mem = pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem n ∧ s'.regs = s.regs ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput =
            s.sailOutput) := by
  have hn' : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_false, hv, Bool.false_and, Bool.and_false,
      pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun v0 t4 f4 => ?_)))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  refine Runs.bind ((unalignedFaultsL_run I A hord M Dr).mono fun b t4' h4 => ?_)
  obtain ⟨rfl, f4'⟩ := h4
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have F4' := F4.trans f4'
  obtain ⟨Dr', -, -, -, -, -, -⟩ := F4'.trans (Frame.refl _)
  have hlse4 : featureAt t4'.regs .FEAT_LSE2 = true := by rw [Dr']; exact M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse4]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  have hq' : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) =
      false := by
    unfold inQuantity16 at hnq; simpa using hnq
  simp only [hq', Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl | rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl | rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
  have F8 := F4'.trans (((f5.trans f6).trans f7).trans f8)
  obtain ⟨Gr, Gm, -, Gc, Gy, Go, -⟩ := F8.trans (Frame.refl _)
  refine Runs.bind (Runs.bind (Runs.ofOk (v := featureAt t8.regs .FEAT_LRCPC3)
    (by unfold HaveLRCPC3Ext; rw [Exception.isFeatureImplemented_run]) (Runs.pure ?_)))
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hW : 8 * 1 ≤ 8 * n := by omega
  have R0 := cross_read_byte_run s c acc A M hord va n P hsame hP hD hmm hwr hout hpres 0 (by omega)
      false
    t8 (by rw [Gm]; rfl) Gr
  rw [BitVec.add_zero] at R0
  refine Runs.bind (R0.mono fun w0 t9 h9 => ?_)
  obtain ⟨b0, m9, r9, c9, y9, o9⟩ := h9
  obtain ⟨dv, hdv⟩ := devpage2_run t9
  refine Runs.bind ⟨_, _, hdv, ?_⟩
  refine Runs.bind (Runs.assert (by split <;> rfl) ?_)
  refine Runs.bind ((runs_forIn_boundsFrom 1 (n - 1) _
    (fun (i : Nat) (val : BitVec (n * 8)) (t : State) =>
      (∀ j < i, (Sail.BitVec.castWidth (m := 8 * n) val).extractLsb' (8 * j) 8 = s.mem.getD (P j).1
          0) ∧
      t.mem = pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem i ∧ t.regs = s.regs ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput)
    ?step _ (bumpState 1195 t9) ⟨?b0, m9, r9.trans Gr, c9.trans Gc, y9.trans Gy, o9.trans Go⟩
        ?hr).mono
      fun val tf hf => Runs.pure ?fin)
  case hr =>
    rw [Int.toNatChecked_of_nonneg _ (by omega)]
    simp [RangeFold.boundsFrom]; omega
  case b0 =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [extractLsb'_castWidth (by omega),
      updateSubrange_byte' _ 7 0 0 0 w0 rfl rfl (by omega) (by omega), if_pos rfl, cast_ex, b0]
  case step =>
    intro i h1 h2 val t hI
    obtain ⟨hv', hm, hr, hc, hy, ho⟩ := hI
    simp only [addInt_natCast]
    refine Runs.bind ((cross_read_byte_run s c acc A M hord va n P hsame hP hD hmm hwr hout hpres i
        (by omega) _
      t hm hr).mono fun w t' h => ?_)
    obtain ⟨bw, m', r', c', y', o'⟩ := h
    refine Runs.pure ⟨_, rfl, fun j hj => ?_, m', r'.trans hr, c'.trans hc, y'.trans hy, o'.trans
        ho⟩
    rw [extractLsb'_castWidth (by omega),
      updateSubrange_byte' _ _ _ i j _ (toNatChecked_lane i) (toNatChecked_lane0 i) (by omega) (by
          omega)]
    split
    · rename_i hji
      subst hji
      rw [cast1_byte, bw]
    · have := hv' j (by omega)
      rw [extractLsb'_castWidth (by omega)] at this
      exact this
  case fin =>
    rw [show 1 + (n - 1) = n by omega] at hf
    obtain ⟨hvals, hm, hr, hc, hy, ho⟩ := hf
    rw [A.be]
    refine Runs.bind ⟨_, _, LdstKit.bigEndian_run tf (by rw [hr]; exact I.execEL0) (by
        rw [hr]; exact I.aarch64)
      (by rw [hr]; exact I.noA32) (by rw [hr]; exact I.aa64el0), ?_⟩
    have hbe' : LdstKit.bigEnd tf.regs = false := by rw [hr]; exact hbe
    simp only [hbe', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨Er, Em, -, Ec, Ey, Eo, -⟩ := (frame_bigEndState tf).trans (Frame.refl _)
    refine Runs.pure ⟨fun j hj => ?_, by rw [Em, hm], by rw [Er, hr], by rw [Ec, hc], by
        rw [Ey, hy], by rw [Eo, ho]⟩
    have := hvals j hj
    rw [extractLsb'_castWidth (by omega)] at this
    rw [extractLsb'_castWidth (by omega), extractLsb'_castWidth (by omega)]
    exact this

end IsaWitness.Std.Mem.Store
