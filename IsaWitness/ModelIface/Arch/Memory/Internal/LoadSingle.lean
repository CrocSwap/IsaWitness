/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Translate.Internal.Run
import IsaWitness.ModelIface.Arch.Memory.Internal.LoadChunk
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.LoadSingleRaw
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

/-- A width cast does not change the ordinary-memory byte projection. -/
theorem PhysicalReadPost.cast {s t : State} {pa n m : Nat} {v : BitVec (n * 8)}
    (equal : m = n) (h : PhysicalReadPost s pa v t) :
    PhysicalReadPost (n := m) s pa (Sail.BitVec.castWidth v) t := by
  subst equal
  rwa [Sail.BitVec.castWidth_eq]

theorem PhysicalReadPost.before {s t u : State} {pa n : Nat} {v : BitVec (n * 8)}
    (frame : DataReadFrame s t) (read : PhysicalReadPost t pa v u) : PhysicalReadPost s pa v u :=
  ⟨frame.trans read.1, frame.mem ▸ read.2⟩

theorem deadReadWord (site bits : Nat) :
    FrameOk (do let label ← occLabel site
                Sail.BitVec.castWidth (m := bits) <$> undefined_bitvector_at label bits) :=
  FrameOk.bind (FrameOk.occ site) fun label => FrameOk.map _ (FrameOk.undefBvAt label bits)

theorem bindChoice {a b : Type} (condition : Prop) [Decidable condition]
    (yes no : SailM a) (next : a → SailM b) :
    ((if condition then yes else no) >>= next) =
      (if condition then yes >>= next else no >>= next) := by split <;> rfl


-- CORE: the three physical paths (single read, two halves, byte loop) agree on value bytes.
theorem transferRead_run {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (aligned pair atomic : Bool)
    (initialStatus : PhysMemRetStatus) (value : BitVec (n * 8))
    (positive : 0 < n) (pairSize : pair = true → n = 8 ∨ n = 16)
    (noWrap : ad.paddress.address.toNat + n ≤ 2 ^ 56)
    (regular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false)
    (present : ∀ i < n, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (transferRead ad n acc aligned pair atomic initialStatus value)
      s (PhysicalReadPost s ad.paddress.address.toNat) := by
  unfold transferRead
  refine Runs.ite (fun _ => ?_) (fun _ => ?_)
  · exact physicalReadWord_run (by simpa only [Nat.add_zero] using regular 0 positive) present
  refine Runs.ite (fun isPair => ?_) (fun _ => ?_)
  · have valid := pairSize (Bool.and_eq_true_iff.mp isPair).2
    have hn : n / 2 + n / 2 = n := by rcases valid with rfl | rfl <;> rfl
    have halfPos : 0 < n / 2 := by omega
    have pairOK : (n == 8 || n == 16) = true := by rcases valid with rfl | rfl <;> rfl
    refine Runs.bind (Runs.assert pairOK ?_)
    refine Runs.bind (Runs.frameOk (deadReadWord 1634 (n / 2 * 8)) fun _ t frame1 => ?_)
    refine Runs.bind (Runs.frameOk (deadReadWord 1635 (n / 2 * 8)) fun _ u frame2 => ?_)
    have frame := DataReadFrame.ofFrame (frame1.trans frame2)
    refine Runs.bind ((physicalReadHalves_run (s := u) (acc := acc) halfPos (by omega)
      (fun i hi => regular i (by omega)) (fun i hi => frame.mem ▸ present i (by omega))).mono
      fun _ _ read =>
          Runs.pure (PhysicalReadPost.cast hn.symm (PhysicalReadPost.before frame read)))
  · exact Runs.bind ((physicalReadLoop_run initialStatus value noWrap regular present).mono
      fun _ _ done => Runs.pure done)


theorem physicalSingle_eq (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (aligned pair : Bool) (status : PhysMemRetStatus) (seed : BitVec (n * 8)) :
    readSinglePhysical ad n acc aligned pair true status seed =
      transferRead ad n acc aligned pair true status seed := by
  simp only [readSinglePhysical, transferRead, ↓reduceIte, physicalReadWord,
    bind_map_left, Sail.BitVec.castWidth_eq]

theorem physicalPair_eq (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (status : PhysMemRetStatus) (seed : BitVec (n * 8)) (legal : n = 8 ∨ n = 16) :
    readSinglePhysical ad n acc true true false status seed =
      transferRead ad n acc true true false status seed := by
  rcases legal with rfl | rfl <;>
    simp (config := { decide := true }) only [readSinglePhysical, transferRead, ↓reduceIte,
        physicalReadWord, physicalReadHalves, advancePhysical, bind_assoc,
      bind_map_left, bindChoice, pure_bind, Sail.BitVec.castWidth_eq] <;> rfl

theorem physicalLoop_eq (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (aligned pair : Bool) (status : PhysMemRetStatus) (seed : BitVec (n * 8))
    (positive : 0 < n) (split : (aligned && pair) = false) :
    readSinglePhysical ad n acc aligned pair false status seed =
      transferRead ad n acc aligned pair false status seed := by
  have limit : (Sail.Int.toNatChecked ((n : Int) - 1) : Int) = (n : Int) - 1 := by
    rw [Int.toNatChecked_of_nonneg _ (by omega), Int.toNat_of_nonneg (by omega)]
  simp only [readSinglePhysical, transferRead, Bool.false_eq_true, split, ↓reduceIte,
    RangeFold.bounds, limit, bind_assoc, pure_bind] <;> rfl

theorem transferRead_eq (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (aligned pair atomic : Bool) (status : PhysMemRetStatus) (seed : BitVec (n * 8))
    (positive : 0 < n) (pairSize : pair = true → n = 8 ∨ n = 16) :
    readSinglePhysical ad n acc aligned pair atomic status seed =
      transferRead ad n acc aligned pair atomic status seed := by
  cases atomic
  · cases aligned <;> cases pair
    · exact physicalLoop_eq _ _ _ _ _ _ _ positive rfl
    · exact physicalLoop_eq _ _ _ _ _ _ _ positive rfl
    · exact physicalLoop_eq _ _ _ _ _ _ _ positive rfl
    · exact physicalPair_eq _ _ _ _ _ (pairSize rfl)
  · exact physicalSingle_eq _ _ _ _ _ _ _

omit hMF in
/-- The normal-WB case is atomic. Otherwise an ordered access requires alignment,
and the model's plain unaligned case uses its fixed LSE2 choice. -/
def transferAtomic (address : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair initial : Bool) : SailM Bool :=
  if ((ad.memattrs.memtype == .MemType_Normal) && (ad.memattrs.inner.attrs == MemAttr_WB)) &&
      (ad.memattrs.outer.attrs == MemAttr_WB) then pure true
  else if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc) then do
    let reject ← (if !aligned then do
        let permit ← ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC
        pure (!permit)
      else pure false : SailM Bool)
    if reject then do
      let fault ← AlignmentFault acc
      AArch64_Abort address fault
      pure initial
    else pure true
  else if aligned then pure (!pair)
  else __IMPDEF_boolean "FEAT_LSE2: access is atomic"

theorem transferAtomic_run (address : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair initial : Bool) (s : State)
    (excl : acc.exclusive = false) (atom : acc.atomicop = false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (transferAtomic address ad acc aligned pair initial) s (fun _ t => t = s) := by
  unfold transferAtomic
  refine Runs.ite (fun _ => Runs.pure rfl) (fun _ => ?_)
  simp only [excl, atom, Bool.false_or]
  refine Runs.ite (fun h => ?_) (fun _ => ?_)
  · simp only [ordered h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact Runs.pure rfl
  · exact Runs.ite (fun _ => Runs.pure rfl) (fun _ => Runs.ofOk (impdef_lse2 s) rfl)


/-- A single translated data load, including the internal split paths. -/
theorem readSingleChunk_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (aligned pair : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairSize : pair = true → n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned pair) s
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
          := by
  unfold AArch64_MemSingle_read__1
  refine Runs.bind (Runs.assert (by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f1 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun initial v f2 => ?_))
  have entry := f1.trans f2
  have J := inScope_same_regs_mem I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : featureAt v.regs .FEAT_LSE2 = true := entry.1 ▸ M.lse2
  have mte : featureAt v.regs .FEAT_MTE2 = false := entry.1 ▸ M.noMTE2
  refine Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert le (Runs.pure (Runs.assert quantity ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mte]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddress J (A.data.elim Or.inl (fun h => Or.inr (Or.inr h))) aligned
      _).mono
    fun ad translated proof => ?_)
  obtain ⟨alt, member, events, agrees, walk, _⟩ := proof
  simp only [hmem] at member
  obtain ⟨pa, attrs, ng, gp, success, regular, noWrap, present⟩ := allGood alt member
  rw [success] at agrees
  obtain ⟨actualVA, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf v) (accessOf acc aligned) va) v = v := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walk
  have walkS : FrameUpd c.ee s translated events alt.update := by
    simpa only [List.nil_append] using FrameEv_then_upd entry.ev walk
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walkS.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walkS.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [I.plain.1, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, noTags]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (v := false)
    (show readReg Register.SPESampleInFlight translated = .ok false translated from
      congrArg (fun b => EStateM.Result.ok b translated) quiet) ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f3 =>
    Runs.frameOk (FrameOk.undefBool label) fun seed stage f4 => ?_))
  refine Runs.bind ((transferAtomic_run va ad acc aligned pair seed stage A.plain.1 A.plain.2.1
      ordered).mono
    fun atomic m hm => ?_)
  subst m
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label t f5 =>
    Runs.frameOk (FrameOk.undefPMRS label) fun initStatus ready f6 => ?_))
  have readyFrame := ((f3.trans f4).trans f5).trans f6
  have whole := FrameUpd_then_frame walkS readyFrame
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by
    rw [actualPA]
    exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    intro i hi
    exact Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned pair atomic
      initStatus initial
    bound pairSize (actualPA ▸ noWrap) actualRegular actualPresent
  have endResult : Runs (transferRead ad n acc aligned pair atomic initStatus initial) ready
      (fun value t => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n value t)
          :=
    transfer.mono (fun result final post => ?_)
  · change Runs (readSinglePhysical ad n acc aligned pair atomic initStatus initial) ready _
    rw [transferRead_eq _ _ _ _ _ _ _ _ bound pairSize]
    exact endResult
  obtain ⟨frame, bytes⟩ := post
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1, frame.mem.trans
      whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes

theorem singleLoad_holds : SingleLoad := by
  intro s va acc aligned pair n c I A M size pairSize quantity chunks ordered
  obtain ⟨value, t, hrun, alt, member, pa, attrs, ng, gp, success, regs, mem, bytes, choice, cycles,
      output, -⟩ :=
    readSingleChunk_run aligned pair I A M size pairSize quantity chunks ordered
  exact ⟨value, t, hrun, alt, member, pa, attrs, ng, gp, success, regs, mem,
    fun i hi => by
      have read : (applyUpdate c.ee s.mem alt.update)[pa + i]? = some (value.extractLsb' (8 * i) 8)
          := bytes i hi
      simp only [Std.ExtHashMap.getD_eq_getD_getElem?, read, Option.getD_some],
    choice, cycles, output⟩


end IsaWitness.Std.Mem.Store
