/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt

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

/-! # Store: acquire/release data stores (`STLR*`), aligned. The model's ordered atomicity rule
gives `atomic`
for an aligned access, as the plain rule does for a non-pair access. -/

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

theorem DataStoreAcc.kindT {acc : AccessDescriptor} (A : DataStoreAcc acc) :
    acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
      acc.acctype = AccessType.AccessType_ASIMD :=
  A.data.elim Or.inl (fun h => Or.inr (Or.inr h))

theorem DataStoreAcc.be {acc : AccessDescriptor} (A : DataStoreAcc acc) :
    BigEndian acc.acctype = BigEndian .AccessType_GPR := by
  rcases A.data with h | h <;> rw [h]
  rfl

/-- An aligned data-store chunk. Ordered transfers write in one operation with either pair flag. -/
theorem storeSingleAlignedData_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (pair : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (notAtomic : acc.atomicop = false)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (permitted : pair = true → (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
                     (Sail.BitVec.castWidth v) s') := by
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
  simp only [Bool.false_and, Bool.false_eq_true]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddress I (dataKind.elim Or.inl (fun kind => Or.inr (Or.inr kind)))
      true (n : Int)).mono fun ad u h => ?_)
  obtain ⟨alt, halt, evs, hag, hupd, hacc⟩ := h
  obtain ⟨pa, a, g, p, hok, hmm, hwrap⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc true) va) s = s := by
    unfold leafBase; split
    · exact regsAt_data (by rcases dataKind with h | h <;> rw [h] <;> rfl) _ _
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
    have finish : Runs (do
        let memstatus ← PhysMemWrite ad n acc none (Sail.BitVec.castWidth v)
        if IsFault__2 memstatus then HandleExternalWriteAbort memstatus ad (n : Int) acc else
            pure ())
        t4 (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
          (Sail.BitVec.castWidth v) s') := by
      refine Runs.bind ((physMemWrite_run ad n acc _ t4 ?_ ?_).mono fun st t5 h5 => ?_)
      · rw [hG', Bool.and_false]
      · exact hU'
      obtain ⟨hf2, hm5, hr5, hc5, hy5, ho5, ht5, e, he5, hme⟩ := h5
      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f1.trans f2).trans f3).trans f4
      have hev : t5.events.toList = s.events.toList ++ (evs ++ [e]) := by
        rw [he5, Fe, Array.toList_push, Ue, List.append_assoc]
      refine Runs.pure ?_
      unfold StorePost
      refine ⟨alt, halt, pa, a, g, p, hok, hr5.trans (Fr.trans Ur), by rw [hm5, Fm, Um, hpa], ?_,
          ?_,
        hc5.trans (Fc.trans Uc), hy5.trans (Fy.trans Uy), ho5.trans (Fo.trans Uo), ht5.trans
            (Ft.trans Ut)⟩
      · left; rw [hev, ← Array.length_toList, List.drop_left, memAccesses_append, hacc, hme, hpa]
      · rw [hev, ← Array.length_toList, List.take_left]
    cases pair
    · cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.or_false, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, Bool.not_true, pure_bind, ite_self] <;>
        exact finish
    · have ordered := permitted rfl
      cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.false_or, Bool.true_or, ordered, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, pure_bind, ite_self] <;>
        exact finish


theorem storeSingleAligned_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (pair : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (permitted : pair = true → (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
                     (Sail.BitVec.castWidth v) s') :=
  storeSingleAlignedData_run pair v I A.data A.plain.2.1 Mlse2 Mmte2 hn hq permitted hall

theorem storeSingleO_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true false v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
                     (Sail.BitVec.castWidth v) s') :=
  storeSingleAligned_run false v I A Mlse2 Mmte2 hn hq (by simp) hall

/-- An aligned store in an ordinary-memory chunk. The exclusive flag selects
the model's aligned atomic transfer even when the descriptor is unordered. -/
theorem memSet2_alignedTransfer_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (pair hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (notAtomic : acc.atomicop = false) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    Runs (Mem_set__2 va n acc pair hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases dataKind with kind | kind <;> rw [kind]
    rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [endian] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have ha : va.toNat % n = 0 := by simpa [isAligned] using hal
  have hA : IsAligned__1 va (if pair then (Int.toNatChecked ((n : Int).ediv 2) : Int) else n) = true
      := by
    cases hpair : pair
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isAligned1_of va n (by omega) ha
    · simp only [↓reduceIte]
      rcases (permitted hpair).1 with rfl | rfl
      · exact isAligned1_of va 4 (by decide) (by omega)
      · exact isAligned1_of va 8 (by decide) (by omega)
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_true, hasimd, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [endian]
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
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsz : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    unfold inQuantity16 at hq
    simp only [hq, ↓reduceIte]
    refine Runs.bind (Runs.assert hsz ?_)
    have hall5 : ∀ alt ∈ (translate c (memOf (LdstKit.bigEndState t4)) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    refine (storeSingleAlignedData_run pair _ I5 dataKind notAtomic hlse5 hmte5 hn hq (fun h =>
        (permitted h).2) hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

theorem memSet2_alignedData_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (pair hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc) (M :
        MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    Runs (Mem_set__2 va n acc pair hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
                     (by omega) v) s') :=
  memSet2_alignedTransfer_run pair hi v I A.data A.plain.2.1 M hn hal hq permitted hle hall hv

theorem memSet2_alignedO_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : DataStoreAcc acc) (M :
        MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc false hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
                     (by omega) v) s') :=
  memSet2_alignedData_run false hi v I A M hn hal hq (by simp) hle hall hv

/-- An aligned data store outside the ASIMD halves branch. Ordered pairs use one chunk. -/
theorem storeDataAligned (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi :
    Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : DataStoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc pair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = plan.zipIdx.foldl (fun m entry =>
        (applyUpdate c.ee m entry.1.2).insert entry.1.1
          ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * entry.2) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.data with h | h <;> rw [h] <;> rfl
  have hal' : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  have hn1 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) true = some (plan.getD i (0, none)) := by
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
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 hp0
  have hget : ∀ i < n, plan.getD i (0, none) = (pa0 + i, u0) := by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLane hn s va c _ I.cfg hal' pa0 u0 hp0 i hi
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
    rw [hacc, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_alignedData_run pair hi v I A M hn hal hq permitted hle hall
      hv
  cases u
  obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, -, -, hc, hy, ho, -⟩ := post
  rw [hacc, alternatives, List.mem_singleton] at halt
  subst halt
  cases hok
  have hout : ∀ i < n, UserView.OutsideLeafWrite u0 (pa0 + i) := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s) _ va _ uu (by
        rw [alternatives]; exact List.mem_singleton_self _)
      huu).2.1
    have hd := hdesc 0 hn1 c (by
        rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact I.cfg)
      uu.addr (by rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va, hacc]; exact hin) j
          hj
      (pa0 + i, u0) (hmemP i hi)
    exact hd heq.symm
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc pair hi v s
    rw [hrun] at h
    exact congrFun h l
  · rw [hmem, hplanEq]
    exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

theorem storeOrdAligned (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : DataStoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          :=
  storeDataAligned s va acc n false hi v c plan I A M hn hal hq hplan
    hmmio hwrapP hdesc (by simp) hle hv


end IsaWitness.Std.Mem.Store
