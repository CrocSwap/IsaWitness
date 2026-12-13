/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd

public noncomputable section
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

/-! # Store: the model's ASIMD 16-byte two-halves branch -/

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

theorem memSet2_vecHalves_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : va.toNat % (n / 2) = 0) (hvec : acc.acctype =
        AccessType.AccessType_ASIMD) (h16 : n = 16)
    (hal16 : va.toNat % 16 = 0)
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
          pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56) :
    Runs (Mem_set__2 va n acc false hi v) s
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
    (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
  have hA : IsAligned__1 va (n : Int) = true := isAligned1_of va n (by omega) (by
      subst h16; exact hal16)
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true
      := by
    have h8 : IsAligned__1 va 8 = true := by simpa using isAligned1_of va 8 (by decide) (by omega)
    rw [hvec, h16, h8]; rfl
  unfold Mem_set__2
  dsimp only
  simp only [↓reduceIte, hA, Bool.not_true, Bool.false_eq_true, hasimd, pure_bind]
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
  have hnK : (Int.toNatChecked ((n : Int).ediv 2)) = 1 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 2 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 4 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 8 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 16 := by rw [hKn]; omega
  refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
  have F8 := F5.trans (((f5.trans f6).trans f7).trans f8)
  obtain ⟨Gr, Gm, -, -, -, -, -⟩ := F8.trans (Frame.refl _)
  have I8 := inScope_same_regs_mem I Gr Gm
  have hmem8 : memOf t8 = memOf s := by unfold memOf; rw [Gm]
  have hlse8 : featureAt t8.regs .FEAT_LSE2 = true := by rw [Gr]; exact M.lse2
  have hmte8 : featureAt t8.regs .FEAT_MTE2 = false := by rw [Gr]; exact M.noMTE2
  have hq1 : inQuantity16 va (Int.toNatChecked ((n : Int).ediv 2)) := by
    apply inQuantity16_of _ (by rw [hKn]; omega)
    rw [hKn]; rcases hn8 with rfl | rfl <;> omega
  have hall8 : ∀ alt ∈ (translate c (memOf t8) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧
        pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    rw [hmem8]; exact hall
  refine Runs.bind ((storeSingle_run true _ I8 A hlse8 hmte8 hnK hq1 hall8).mono fun _ t9 h9 => ?_)
  rw [hmem8] at h9
  have P1 := StorePost.before F8 h9
  obtain ⟨I9, hall9⟩ := second _ t9 P1
  have hr9 : t9.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := P1; exact h
  have hlse9 : featureAt t9.regs .FEAT_LSE2 = true := by rw [hr9]; exact M.lse2
  have hmte9 : featureAt t9.regs .FEAT_MTE2 = false := by rw [hr9]; exact M.noMTE2
  have hq2 : inQuantity16 (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int))
      (Int.toNatChecked ((n : Int).ediv 2)) := by
    apply inQuantity16_of _ (by rw [hKn]; omega)
    have ht : (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int)).toNat = (va.toNat
        + (Int.toNatChecked ((n : Int).ediv 2))) % 2 ^ 64 := by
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
      (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
    all_goals (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢); omega
  · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
      extractLsb'_cast]
    · congr 1
      (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
    all_goals (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢); omega
private theorem memSingleSet_unaligned_pair (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) (v : BitVec (n * 8)) :
    AArch64_MemSingle_set__1 va n acc false pair v =
      AArch64_MemSingle_set__1 va n acc false false v := by
  unfold AArch64_MemSingle_set__1
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem pairPost_of_storePost {s t : State} {r : Result} {ee : Bool} {n : Nat}
    {v : BitVec (8 * n)} (h : StorePost s r ee n v t) : PairPost s r ee n v t := by
  obtain ⟨alt, member, pa, attrs, g, p, outcome, regs, mem, -, -, choice, cycles, output⟩ := h
  exact ⟨alt, member, pa, attrs, g, p, outcome, regs, mem, choice, cycles, output⟩

/-- Execute a plain store chunk with the model's pair flag and alignment flag. -/
theorem storeSinglePlain_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (aligned pair : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc aligned pair v) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
        (Sail.BitVec.castWidth v) t) := by
  cases aligned
  · rw [memSingleSet_unaligned_pair]
    exact (storeSingle_run false v I A lse mte hn hq hall).mono fun _ _ h => pairPost_of_storePost h
  · cases pair
    · exact (storeSingle_run true v I A lse mte hn hq hall).mono fun _ _ h =>
        pairPost_of_storePost h
    · exact storePair_run v I A lse mte (hp rfl) hq hall

theorem DataStoreAcc.toPlain {acc : AccessDescriptor} (A : DataStoreAcc acc)
    (h : (acc.acqsc || acc.acqpc || acc.relsc) = false) : StoreAcc acc := by
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨A.data, A.write, A.read, ⟨A.plain.1, A.plain.2.1, h.1.1, h.1.2, h.2, A.plain.2.2⟩⟩

theorem DataStoreAcc.ofPlain {acc : AccessDescriptor} (A : StoreAcc acc) : DataStoreAcc acc :=
  ⟨A.gpr, A.write, A.read, ⟨A.plain.1, A.plain.2.1, A.plain.2.2.2.2.2⟩⟩

theorem storeSingleData_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (aligned pair : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc aligned pair v) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
        (Sail.BitVec.castWidth v) t) := by
  cases ho : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact storeSinglePlain_run aligned pair v I (A.toPlain ho) lse mte hn hp hq hall
  · have hal := ordered ho
    subst aligned
    exact (storeSingleAligned_run pair v I A lse mte hn hq (fun _ => ho) hall).mono
      fun _ _ post => pairPost_of_storePost post

private theorem memSet2_vecHalvesData_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg} {n : Nat}
    (pair hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc) (M :
        MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : va.toNat % (n / 2) = 0) (hvec : acc.acctype =
        AccessType.AccessType_ASIMD) (h16 : n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (if pair then n / 2 else n)))
        va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧
        pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56)
    (second : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      PairPost s (translate c (memOf s) (accessOf acc (isAligned va (if pair then n / 2 else n)))
          va) c.ee (Int.toNatChecked ((n : Int).ediv 2)) LO t1 →
      InScope t1 (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int)) acc c ∧
      ∀ alt ∈ (translate c (memOf t1) (accessOf acc (isAligned va (if pair then n / 2 else n)))
          (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧
          pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56) :
    Runs (Mem_set__2 va n acc pair hi v) s
      (fun _ s' => ∃ (LO HI : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
        (∀ j < (Int.toNatChecked ((n : Int).ediv 2)), LO.extractLsb' (8 * j) 8 = (BitVec.cast (by
            omega) v : BitVec (8 * n)).extractLsb' (8 * j) 8) ∧
        (∀ j < (Int.toNatChecked ((n : Int).ediv 2)), HI.extractLsb' (8 * j) 8 =
          (BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * ((Int.toNatChecked ((n :
              Int).ediv 2)) + j)) 8) ∧
        PairPost s (translate c (memOf s) (accessOf acc (isAligned va (if pair then n / 2 else n)))
            va) c.ee (Int.toNatChecked ((n : Int).ediv 2)) LO t1 ∧
        PairPost t1 (translate c (memOf t1) (accessOf acc (isAligned va (if pair then n / 2 else
            n))) (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int))) c.ee
          (Int.toNatChecked ((n : Int).ediv 2)) HI s') := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
  let aligned := isAligned va (if pair then n / 2 else n)
  have hordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true := by
    intro ho
    cases pair
    · simpa only [aligned, Bool.false_eq_true, ↓reduceIte] using ordered ho
    · simp only [aligned, ↓reduceIte, isAligned, beq_iff_eq]
      exact hal2
  have hA : IsAligned__1 va (if pair then (Int.toNatChecked ((n : Int).ediv 2) : Int) else n) =
      aligned := by
    cases pair
    · simp only [Bool.false_eq_true, ↓reduceIte, aligned]
      cases ha : isAligned va n
      · exact isAligned1_false va n hn ha
      · apply isAligned1_of va n (by omega)
        simpa [isAligned] using ha
    · simp only [↓reduceIte, hKn, aligned]
      have h := isAligned1_of va (n / 2) (by omega) hal2
      simpa [isAligned, hal2] using h
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true
      := by
    have h8 : IsAligned__1 va 8 = true := by
        simpa using isAligned1_of va 8 (by decide) (by simpa [h16] using hal2)
    rw [hvec, h16, h8]; rfl
  unfold Mem_set__2
  dsimp only
  simp only [hA, hasimd, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  have gate : Runs (if !aligned then (AArch64_UnalignedAccessFaults acc va n) else pure false)
      t4 (fun b t => b = false ∧ Frame t4 t) := by
    cases ha : aligned
    · have plain : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
        cases ho : (acc.acqsc || acc.acqpc || acc.relsc)
        · rfl
        · exact False.elim (Bool.noConfusion ((hordered ho).symm.trans ha))
      exact unalignedFaults_run I (A.toPlain plain) M F4.1
    · exact Runs.pure ⟨rfl, Frame.refl _⟩
  refine Runs.bind (gate.mono fun b t4' h => ?_)
  obtain ⟨rfl, f4'⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte]
  have F4' := F4.trans f4'
  have Dr := F4'.1
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4' (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4'.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4'.trans (frame_bigEndState t4')
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4') = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_LSE2 = true := by
      rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_MTE2 = false := by
      rw [Er]; exact M.noMTE2
  have hnK : (Int.toNatChecked ((n : Int).ediv 2)) = 1 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 2 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 4 ∨ (Int.toNatChecked ((n : Int).ediv 2)) = 8 ∨
      (Int.toNatChecked ((n : Int).ediv 2)) = 16 := by rw [hKn]; omega
  refine Runs.bind (Runs.assert (by rcases hn8 with rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
  have F8 := F5.trans (((f5.trans f6).trans f7).trans f8)
  obtain ⟨Gr, Gm, -, -, -, -, -⟩ := F8.trans (Frame.refl _)
  have I8 := inScope_same_regs_mem I Gr Gm
  have hmem8 : memOf t8 = memOf s := by unfold memOf; rw [Gm]
  have hlse8 : featureAt t8.regs .FEAT_LSE2 = true := by rw [Gr]; exact M.lse2
  have hmte8 : featureAt t8.regs .FEAT_MTE2 = false := by rw [Gr]; exact M.noMTE2
  have hq1 : inQuantity16 va (Int.toNatChecked ((n : Int).ediv 2)) := by
    apply inQuantity16_of _ (by rw [hKn]; omega)
    rw [hKn]; rcases hn8 with rfl | rfl <;> omega
  have hall8 : ∀ alt ∈ (translate c (memOf t8) (accessOf acc (isAligned va (if pair then n / 2 else
      n))) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)), isMMIO
          (pa + i) = false) ∧
        pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    rw [hmem8]; exact hall
  refine Runs.bind ((storeSingleData_run aligned pair _ I8 A hlse8 hmte8 hnK
      (fun _ => .inl (by rw [hKn, h16])) hq1 hordered hall8).mono fun _ t9 h9 => ?_)
  rw [hmem8] at h9
  have P1 := PairPost.before F8 h9
  obtain ⟨I9, hall9⟩ := second _ t9 P1
  have hr9 : t9.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, h, _, _, _, _⟩ := P1; exact h
  have hlse9 : featureAt t9.regs .FEAT_LSE2 = true := by rw [hr9]; exact M.lse2
  have hmte9 : featureAt t9.regs .FEAT_MTE2 = false := by rw [hr9]; exact M.noMTE2
  have hq2 : inQuantity16 (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int))
      (Int.toNatChecked ((n : Int).ediv 2)) := by
    apply inQuantity16_of _ (by rw [hKn]; omega)
    have ht : (Sail.BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2) : Int)).toNat = (va.toNat
        + (Int.toNatChecked ((n : Int).ediv 2))) % 2 ^ 64 := by
      unfold Sail.BitVec.addInt
      rw [BitVec.toNat_add, show (BitVec.ofInt 64 (((Int.toNatChecked ((n : Int).ediv 2)) : Nat) :
          Int)).toNat = (Int.toNatChecked ((n : Int).ediv 2)) by
        rw [BitVec.toNat_ofInt, hKn]; rcases hn8 with rfl | rfl <;> rfl]
    rw [ht, hKn]
    rcases hn8 with rfl | rfl <;> omega
  refine (storeSingleData_run aligned pair _ I9 A hlse9 hmte9 hnK
      (fun _ => .inl (by rw [hKn, h16])) hq2 hordered hall9).mono fun _ s' h => ?_
  refine ⟨_, _, t9, fun j hj => ?_, fun j hj => ?_, P1, h⟩
  · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
      extractLsb'_cast]
    · congr 1
      (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
    all_goals (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢); omega
  · rw [extractLsb'_castWidth _, extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract,
      extractLsb'_cast]
    · congr 1
      (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]); omega
    all_goals (try simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2] at hj ⊢); omega

/-- The ASIMD halves store plan for plain and ordered descriptors. -/
theorem storeVec_halvesData (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (pair hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : DataStoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hvec : acc.acctype =
        AccessType.AccessType_ASIMD) (h16 : n = 16)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ s', Mem_set__2 va n acc pair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = plan.zipIdx.foldl (fun m entry =>
        (applyUpdate c.ee m entry.1.2).insert entry.1.1
          ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * entry.2) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  let aligned := isAligned va (if pair then n / 2 else n)
  have hacc : accessOf acc aligned =
      { fetch := false, read := false, write := true, aligned := aligned } := by
    unfold accessOf; rw [A.read, A.write]; rcases A.data with h | h <;> rw [h] <;> rfl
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
        some (pa, u) → okResult (translate c (memOf s) (accessOf acc aligned) x) = some (pa, u) :=
            by
    intro x pa u h
    rw [hacc]
    cases b
    · rw [translate_aligned_irrel _ _ _ _ _ _ _ aligned h]
      exact h
    · have ha : aligned = true := by
        cases pair
        · simpa only [aligned, Bool.false_eq_true, ↓reduceIte] using hb
        · simpa only [aligned, ↓reduceIte] using hal2
      simpa only [ha] using h
  have sameReads : ∀ m x, (translate c m (accessOf acc aligned) x).reads =
      (translate c m (accessOf acc true) x).reads := fun m x => reads_acc_irrel c m _ _ x rfl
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
    rw [sameReads] at hin
    exact hdesc 0 hn1 c (by rw [h0]; exact I.cfg) uu.addr (by rw [h0]; exact hin) j hj (pa0 + i, u0)
      (hmem0 i hi) heq.symm
  have hout1 : ∀ j < (Int.toNatChecked ((n : Int).ediv 2)), UserView.OutsideLeafWrite u1 (pa1 + j)
      := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s) _ (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv
        2))) _ uu (by rw [alts1]; exact List.mem_singleton_self _) huu).2.1
    rw [sameReads] at hin
    exact hdesc (Int.toNatChecked ((n : Int).ediv 2)) hKlt c I2.cfg uu.addr hin j hj (pa1 + i, u1)
        (hmem1 i hi) heq.symm
  -- the second half's translation after the first half's store
  have key : ∀ (LO : BitVec (8 * (Int.toNatChecked ((n : Int).ediv 2)))) (t1 : State),
      PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      t1.regs = s.regs ∧ t1.mem = storeBytes (applyUpdate c.ee s.mem u0) pa0 LO ∧
      (translate c (memOf t1) (accessOf acc aligned) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
          Int).ediv 2)))).reads =
        (translate c (memOf s) (accessOf acc aligned) (va + BitVec.ofNat 64 (Int.toNatChecked ((n :
            Int).ediv 2)))).reads ∧
      ∃ u1', okResult (translate c (memOf t1) (accessOf acc aligned) (va + BitVec.ofNat 64
          (Int.toNatChecked ((n : Int).ediv 2)))) = some (pa1, u1') ∧
        (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
    intro LO t1 P1
    obtain ⟨alt, halt, pa, a, g, p, hok, hr, hm, -, -, -⟩ := P1
    rw [alts0, List.mem_singleton] at halt
    subst halt
    cases hok
    -- memory with only the first half's leaf update
    have hB : (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc aligned)
        (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))).reads =
          (translate c (memOf s) (accessOf acc aligned) (va + BitVec.ofNat 64 (Int.toNatChecked ((n
              : Int).ediv 2)))).reads ∧
        ∃ u1', okResult (translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc
            aligned) (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))) =
          some (pa1, u1') ∧ (u1' = u1 ∨ (u1' = none ∧ u1 = u0)) := by
      cases hu0 : u0 with
      | none => exact ⟨rfl, u1, hpK', .inl rfl⟩
      | some U =>
        rw [memOf_applyUpdate]
        obtain ⟨hr2, hk2⟩ := translate_after_update c (memOf s) (accessOf acc aligned) va (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))
          (alt := ⟨.ok pa0 attrs0 nG0 gp0, u0⟩) (by rw [alts0]; exact List.mem_singleton_self _) rfl
              hu0 hpK'
        refine ⟨hr2, ?_⟩
        rcases hk2 with hk2 | ⟨hu1, hk2⟩
        · exact ⟨u1, hk2, .inl rfl⟩
        · exact ⟨none, hk2, .inr ⟨rfl, hu1⟩⟩
    obtain ⟨hBr, u1', hBok, hBu⟩ := hB
    -- the data bytes are outside the second walk's reads
    have hA : translate c (memOf t1) (accessOf acc aligned) (va + BitVec.ofNat 64 (Int.toNatChecked
        ((n : Int).ediv 2))) =
        translate c (fun x => (applyUpdate c.ee s.mem u0).getD x 0) (accessOf acc aligned) (va +
            BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2))) := by
      apply readSetLocal
      intro a ha j hj
      rw [hBr, sameReads] at ha
      show (applyUpdate c.ee s.mem u0).getD (a + j) 0 = t1.mem.getD (a + j) 0
      rw [hm, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
        storeBytes_getElem?_out]
      intro i hi he
      exact hdesc (Int.toNatChecked ((n : Int).ediv 2)) hKlt c I2.cfg a ha j hj (pa0 + i, u0) (hmem0
          i hi) he
    exact ⟨hr, hm, by rw [hA, hBr], u1', by rw [hA]; exact hBok, hBu⟩
  have hall1 : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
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
      PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee (Int.toNatChecked ((n :
          Int).ediv 2)) LO t1 →
      InScope t1 (Sail.BitVec.addInt va ((Int.toNatChecked ((n : Int).ediv 2)) : Int)) acc c ∧
      ∀ alt ∈ (translate c (memOf t1) (accessOf acc aligned) (Sail.BitVec.addInt va
          ((Int.toNatChecked ((n : Int).ediv 2)) : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < (Int.toNatChecked ((n : Int).ediv 2)),
            isMMIO (pa + i) = false) ∧ pa + (Int.toNatChecked ((n : Int).ediv 2)) ≤ 2 ^ 56 := by
    intro LO t1 P1
    obtain ⟨hr, hm, hrd, u1', hok, -⟩ := key LO t1 P1
    rw [hadd]
    have hread : (translate c (memOf t1) (accessOf acc true)
        (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))).reads =
        (translate c (memOf s) (accessOf acc true)
        (va + BitVec.ofNat 64 (Int.toNatChecked ((n : Int).ediv 2)))).reads :=
      (sameReads (memOf t1) _).symm.trans (hrd.trans (sameReads (memOf s) _))
    refine ⟨inScope_transport I2 hr hread (fun x hx => ?_), ?_⟩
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
  obtain ⟨u, s', hrun, post⟩ := memSet2_vecHalvesData_run pair hi v I A M hn8 (by
      rw [← hKn]; exact hal2') hvec h16 ordered hle hall1 second
  cases u
  obtain ⟨LO, HI, t1, hlo, hhi, P1, P2⟩ := post
  obtain ⟨hr1, hm1, -, u1', hok1, hu1'⟩ := key LO t1 P1
  obtain ⟨-, -, -, -, -, -, -, -, -, hc1, hy1, ho1, -⟩ := P1
  obtain ⟨alt2, halt2, pa2, a2, g2, p2, hok2, hr2, hm2, hc2, hy2, ho2, -⟩ := P2
  rw [hadd] at halt2
  have ⟨attrs2, nG2, gp2, alts2⟩ := UserView.okResult_singleton _ pa1 u1' hok1
  rw [alts2, List.mem_singleton] at halt2
  subst halt2
  cases hok2
  refine ⟨s', hrun, ?_, by rw [hr2, hr1], fun x => cfgAt_regs_only s s' x (hr2.trans hr1), ?_,
    hc2.trans hc1, hy2.trans hy1, ho2.trans ho1⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc pair hi v s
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


theorem storeVec_halvesPlain (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (pair hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hvec : acc.acctype =
        AccessType.AccessType_ASIMD) (h16 : n = 16)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ s', Mem_set__2 va n acc pair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = plan.zipIdx.foldl (fun m entry =>
        (applyUpdate c.ee m entry.1.2).insert entry.1.1
          ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * entry.2) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true := by
    intro h
    simp only [A.plain.2.2.1, A.plain.2.2.2.1, A.plain.2.2.2.2.1, Bool.or_false, Bool.false_eq_true]
        at h
  exact storeVec_halvesData s va acc n pair hi v c plan I (.ofPlain A) M hn8 hal2 hvec h16
    hsame hplan hmmio hwrapP hdesc ordered hle


theorem storeVec_halves (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = true) (hvec : acc.acctype =
        AccessType.AccessType_ASIMD) (h16 : n = 16)
    (hal16 : va.toNat % 16 = 0)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have _ := hal16
  exact storeVec_halvesPlain s va acc n false hi v c plan I A M hn8 hal2 hvec h16
    hsame hplan hmmio hwrapP hdesc hle

end IsaWitness.Std.Mem.Store
