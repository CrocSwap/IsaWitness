/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.LoadRead2
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store

theorem loadAlignment_run {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (aligned : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc)
    (M : MemPremises s) (sameRegs : t.regs = s.regs)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false) t
      (fun b u => b = false ∧ Frame t u) := by
  cases ha : aligned
  · have noOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · have := ordered h
        simp only [ha, Bool.false_eq_true] at this
    simp only [Bool.not_false, ↓reduceIte]
    unfold AArch64_UnalignedAccessFaults
    refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck sameRegs
      fun after frame => ?_)
    have hg : (acc.acctype == AccessType.AccessType_GCS) = false := by
      rcases A.data with kind | kind <;> rw [kind] <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hg, A.plain.1, A.plain.2.1, A.plain.2.2,
      noOrdered, I.plain.2.2.2.1, Bool.or_false]
    exact Runs.pure ⟨rfl, frame⟩
  · exact Runs.pure ⟨rfl, .refl _⟩


omit hMF in
/-- MemRead2's two occurrence draws and its pre-transfer alignment check. -/
def beforeRead2 {α : Type} (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (aligned : Bool) (next : BitVec (n * 8) → SailM α) : SailM α := do
  let _ ← ((do undefined_Constraint (← occLabel 1640) ()) : SailM Constraint)
  let value ← ((do
    Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel 1641) (Int.toNatChecked ((n : Int)
        * 8))) :
      SailM (BitVec (n * 8)))
  let fault ← ((if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false) : SailM
      Bool)
  if fault then
    let cause ← AlignmentFault acc
    AArch64_Abort va cause
  next value

theorem beforeRead2_run {α : Type} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} {next : BitVec (n * 8) → SailM α} {P : α → State → Prop}
    (aligned : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (continuation : ∀ value t, Frame s t → Runs (next value) t P) :
    Runs (beforeRead2 va n acc aligned next) s P := by
  unfold beforeRead2
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label u f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ u' f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label v f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun value v' f4 => ?_))
  have initial := ((f1.trans f2).trans f3).trans f4
  refine Runs.bind ((loadAlignment_run aligned I A M initial.1 ordered).mono
    fun fault after ⟨noFault, frame⟩ => ?_)
  simp only [noFault, Bool.false_eq_true, ↓reduceIte]
  exact continuation value after (initial.trans frame)

/-- The ASIMD 16-byte dispatch advances the virtual address between its two reads.
Each half uses the same model alignment flag. The final endian query is little-endian. -/
theorem memRead2_vectorHalves_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (pair hi : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (vector : acc.acctype = .AccessType_ASIMD) (eightAligned : va.toNat % 8 = 0)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (first : ∀ alt ∈ (translate c (memOf s)
        (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56
          ∧
        ∀ i < 8, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (second : ∀ (low : BitVec 64) (middle : State),
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          va)
        c.ee 8 low middle →
      InScope middle (BitVec.addInt va 8) acc c ∧
      ∀ alt ∈ (translate c (memOf middle) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^
            56 ∧
          ∀ i < 8, ((applyUpdate c.ee middle.mem alt.update).get? (pa + i)).isSome) :
    Runs (Mem_read__2 va 16 acc pair hi) s
      (VectorReadPost s va acc c (IsAligned__1 va (if pair then 8 else 16))) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have q1 : inQuantity16 va 8 := inQuantity16_of (by omega) (by decide)
  have highAddr : (BitVec.addInt va 8).toNat = (va.toNat + 8) % 2 ^ 64 := by
    unfold Sail.BitVec.addInt
    rw [BitVec.toNat_add]
    rfl
  have q2 : inQuantity16 (BitVec.addInt va 8) 8 := inQuantity16_of (by rw [highAddr]; omega) (by
      decide)
  have endianBefore : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have notNV : (acc.acctype == .AccessType_NV2) = false := by rw [vector]; rfl
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s endianBefore] at little
    exact Option.some.inj little
  unfold Mem_read__2
  refine beforeRead2_run aligned I A M ordered fun _ after entry => ?_
  have initialScope := inScope_same_regs_mem I entry.1 entry.2.1
  have mem0 : memOf after = memOf s := by unfold memOf; rw [entry.2.1]
  have M1 : MemPremises after :=
    ⟨entry.1 ▸ M.lse2, entry.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) entry.1).trans M.noAlignCheck⟩
  have first1 : ∀ alt ∈ (translate c (memOf after) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56
          ∧
        ∀ i < 8, ((applyUpdate c.ee after.mem alt.update).get? (pa + i)).isSome := by
    rw [mem0, entry.2.1]
    exact first
  have dispatched : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) =
      true := by
    rw [vector, h8]
    rfl
  simp only [dispatched, ↓reduceIte]
  have halfSize : Int.toNatChecked (((16 : Nat) : Int).ediv 2) = 8 := rfl
  simp only [halfSize]
  refine Runs.bind (Runs.bind (runs_map ((readSingleChunk_run aligned pair initialScope A M1
    (by decide) (fun _ => Or.inl rfl) q1 first1 ordered).mono fun low mid hlow => ?_)))
  rw [mem0] at hlow
  have lowPost := ReadPost.before entry hlow
  obtain ⟨nextScope, nextData⟩ := second low mid lowPost
  have regsMid : mid.regs = s.regs := by
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := lowPost
    exact regs
  have M2 : MemPremises mid :=
    ⟨regsMid ▸ M.lse2, regsMid ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) regsMid).trans M.noAlignCheck⟩
  refine Runs.bind (runs_map ((readSingleChunk_run aligned pair nextScope A M2
    (by decide) (fun _ => Or.inl rfl) q2 nextData ordered).mono fun high t hhigh => ?_))
  have hregs : t.regs = mid.regs := by
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := hhigh
    exact regs
  have regs := hregs.trans regsMid
  simp only [Sail.BitVec.castWidth_eq]
  refine Runs.pure ?_
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ notNV t (regs ▸ endianBefore), ?_⟩
  simp only [regs, le, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure ⟨low, high, mid, rfl, lowPost, ReadPost.after hhigh (frame_bigEndState t)⟩


/-- The one-chunk non-pair branch inside an aligned 16-byte quantity, including a
plain unaligned load. ASIMD 16-byte halves are covered separately. -/
theorem memRead2_quantitySingle_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} (hi : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (q : inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (n : Int) = true)
    (chunk : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :
    Runs (Mem_read__2 va n acc false hi) s
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int)))
                        va) c.ee n value t) := by
  have notNV : (acc.acctype == .AccessType_NV2) = false := by
    rcases A.data with kind | kind <;> rw [kind] <;> rfl
  have pre : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s pre] at little
    exact Option.some.inj little
  let aligned := IsAligned__1 va (n : Int)
  unfold Mem_read__2
  refine beforeRead2_run aligned I A M ordered fun _ t frame => ?_
  have ready := inScope_same_regs_mem I frame.1 frame.2.1
  have hmem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
  have M' : MemPremises t :=
    ⟨frame.1 ▸ M.lse2, frame.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) frame.1).trans M.noAlignCheck⟩
  have tChunk : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          ∧
        ∀ i < n, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome := by
    rw [hmem, frame.2.1]
    exact chunk
  simp only [noHalves, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, M'.lse2]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  have leSize : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.assert leSize (Runs.pure ?_))
  rw [show (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true
      from q]
  simp only [↓reduceIte]
  refine runs_map ((readSingleChunk_run aligned false ready A M' size
    (fun h => False.elim (Bool.false_ne_true h)) q tChunk ordered).mono fun value endState read =>
        ?_)
  rw [hmem] at read
  have readOriginal := ReadPost.before frame read
  have regs : endState.regs = s.regs := by
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := readOriginal
    exact regs
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ notNV endState (regs ▸ pre), ?_⟩
  simp only [regs, le, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure (ReadPost.cast (ReadPost.cast (ReadPost.after readOriginal (frame_bigEndState
      endState))))



end IsaWitness.Std.Mem.Store
