/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof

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

/-!
# Ordinary-memory LSE atomic read-modify-write

One Sail translation supplies both the data read and the optional data write. The
read sees the post-translation memory, including the selected leaf update. The
compare-failure path still reads and applies the walk's effects.
-/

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

namespace IsaWitness.Std.Mem.Store.Atomic

theorem atomicAcc_of_builder (op : MemAtomicOp) (acquire release tagChecked : Bool)
    (draw : AccessDescriptor) (regs : Regs) :
    AtomicAcc (IsaWitness.Std.Mem.accAtomicOp0 op acquire release tagChecked draw regs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem modelResultMatcher {α : Type} (op : MemAtomicOp)
    (add bic eor orr smax smin umax umin swp cas gcs : Unit → α) :
    MemAtomic.match_3 (fun _ => α) op add bic eor orr smax smin umax umin swp cas gcs =
      result.match_1 (fun _ => α) op add bic eor orr smax smin umax umin swp cas gcs := by
  cases op <;> rfl


/-- The two device windows are distinguished by the model's 64 KiB page-number slice. -/
theorem dataPage {pa : BitVec 56} (h : isMMIO pa.toNat = false) :
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false) ∧
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp h
  exact ⟨slice_ne _ _ (by exact beq_eq_false_iff_ne.mp gic),
    slice_ne _ _ (by exact beq_eq_false_iff_ne.mp uart)⟩

theorem dataRead {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (hn : 0 < n) (h : DataChunk s.mem ad.paddress.address.toNat n) :
    Runs (PhysMemRead ad n acc none) s (fun r t =>
      IsFault__2 r.1 = false ∧
      (∀ i < n, s.mem.get? (ad.paddress.address.toNat + i) = some (r.2.extractLsb' (8 * i) 8)) ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
      t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
      ∃ e, t.events = s.events.push e ∧ memAccesses [e] = [(false, ad.paddress.address.toNat, n)])
          :=
  let pages := dataPage (by simpa only [Nat.add_zero] using h.1 0 hn)
  (physMemRead_run ad n acc s (by simp only [pages.1, Bool.and_false]) pages.2 h.2).mono
    fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7, _, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem dataWrite {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (v : BitVec (8 * n)) (h : isMMIO ad.paddress.address.toNat = false) :
    Runs (PhysMemWrite ad n acc none v) s (fun st t =>
      IsFault__2 st = false ∧ t.mem = storeBytes s.mem ad.paddress.address.toNat v ∧
      t.regs = s.regs ∧ t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧
      t.sailOutput = s.sailOutput ∧ ∃ e, t.events = s.events.push e ∧
        memAccesses [e] = [(true, ad.paddress.address.toNat, n)]) :=
  let pages := dataPage h
  (physMemWrite_run ad n acc v s (by simp only [pages.1, Bool.and_false]) pages.2).mono
    fun _ _ ⟨h1, h2, h3, h4, h5, h6, _, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem narrowWord {n : Nat} (x : BitVec (8 * n)) :
    Sail.Int.toNatChecked ((Sail.BitVec.length x : Int).ediv 8) = n := by
  show Sail.Int.toNatChecked (((8 * n : Nat) : Int).ediv 8) = n
  have len : ((8 * n : Nat) : Int).ediv 8 = (n : Int) := by
    rw [Int.natCast_mul]
    change (8 * (n : Int)) / 8 = n
    exact Int.mul_ediv_cancel_left _ (by decide : (8 : Int) ≠ 0)
  rw [len, Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast]

theorem castWord {bits middle : Nat} (same : middle = bits) (word : BitVec bits) :
    (Sail.BitVec.castWidth (m := bits) (Sail.BitVec.castWidth (m := middle) word)) = word := by
  subst middle
  simp only [Sail.BitVec.castWidth_eq]

theorem bigEndFalse {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (h : LdstKit.bigEnd s.regs = false) (regs : t.regs = s.regs) :
    BigEndian acc.acctype t = .ok false (LdstKit.bigEndState t) := by
  rw [gpr, LdstKit.bigEndian_run t (regs ▸ I.execEL0) (regs ▸ I.aarch64)
    (regs ▸ I.noA32) (regs ▸ I.aa64el0), regs, h]


theorem deadWord (site bits : Nat) :
    FrameOk (do
      let label ← occLabel site
      (Sail.BitVec.castWidth (m := bits)) <$> undefined_bitvector_at label bits) :=
  FrameOk.bind (FrameOk.occ site) fun label => FrameOk.map _ (FrameOk.undefBvAt label bits)

private theorem withoutSample {bits : Nat} {s : State} {old : BitVec bits}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {P : BitVec bits → State → Prop}
    (quiet : Register.SPESampleInFlight.get s.regs = false) (finished : P old s) :
    Runs (do
      let sampling ← readReg Register.SPESampleInFlight
      if sampling then SPESampleLoadStore false acc ad
      pure old) s P :=
  Runs.bind (Runs.ofOk (congrArg (fun b => EStateM.Result.ok b s) quiet) (Runs.pure finished))

private theorem recorded {α : Type} {m : SailM α} {s : State} {P : α → State → Prop}
    (h : Runs m s P) : Runs m s (fun v t => m s = .ok v t ∧ P v t) := by
  obtain ⟨v, t, run, post⟩ := h
  exact ⟨v, t, run, run, post⟩

def WritePath {n : Nat} (op : MemAtomicOp) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (compare operand : BitVec (8*n)) (r : State)
    (old : BitVec (8*n)) (t : State) : Prop :=
  if (result op old compare operand).1 then t.events = r.events else
    ∃ u status, u.events = r.events ∧
      PhysMemWrite ad n acc none (result op old compare operand).2 u = .ok status t

private theorem afterReadPath {s t : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} {op : MemAtomicOp} {compare operand old : BitVec (8 * n)}
    (readBytes : ∀ i < n,
      s.mem.get? (ad.paddress.address.toNat + i) = some (old.extractLsb' (8 * i) 8))
    (readMem : t.mem = s.mem) (readRegs : t.regs = s.regs) (readChoice : t.choiceState =
        s.choiceState)
    (readCycles : t.cycleCount = s.cycleCount) (readOutput : t.sailOutput = s.sailOutput)
    (readEvents : ∃ ev, t.events = s.events.push ev ∧
      memAccesses [ev] = [(false, ad.paddress.address.toNat, n)])
    (hmm : isMMIO ad.paddress.address.toNat = false)
    (endian : BigEndian acc.acctype t = .ok false (LdstKit.bigEndState t))
    (quiet : Register.SPESampleInFlight.get s.regs = false) :
    Runs (let ret := (do
        let sampled ← readReg Register.SPESampleInFlight
        if sampled then SPESampleLoadStore false acc ad
        pure old : SailM (BitVec (8 * n)))
      if !(result op old compare operand).1 then do
        let be ← BigEndian acc.acctype
        let word := (result op old compare operand).2
        let status ← PhysMemWrite ad n acc none (if be then reverse_endianness word else word)
        let _ ← (if IsFault__2 status then HandleExternalWriteAbort status ad n acc else pure ())
        ret
      else ret) t (fun v u => DataPost op compare operand s ad.paddress.address.toNat v u ∧
        v = old ∧ WritePath op ad acc compare operand t v u) := by
  obtain ⟨readEvent, hevents, hread⟩ := readEvents
  unfold DataPost
  cases hfail : (result op old compare operand).1
  · simp only [Bool.not_false, ↓reduceIte]
    refine Runs.bind ⟨false, _, endian, ?_⟩
    refine Runs.bind ((recorded (dataWrite (acc := acc) (n := n) (result op old compare operand).2
      hmm)).mono
      fun status u ⟨written, effect⟩ => ?_)
    obtain ⟨statusOK, memory, regs, choice, cycles, output, writeEvent, events, hwrite⟩ := effect
    simp only [statusOK, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have frame := frame_bigEndState t
    refine withoutSample (old := old) (P := (fun v u => DataPost op compare operand s
      ad.paddress.address.toNat v u ∧
        v = old ∧ WritePath op ad acc compare operand t v u))
      ((regs.trans (frame.1.trans readRegs)) ▸ quiet) ⟨⟨readBytes, ?_, regs.trans (frame.1.trans
          readRegs),
      choice.trans (frame.2.2.2.1.trans readChoice), cycles.trans (frame.2.2.2.2.1.trans
          readCycles),
      output.trans (frame.2.2.2.2.2.1.trans readOutput), [readEvent, writeEvent], ?_, ?_⟩, rfl, ?_⟩
    · simp only [memory, frame.2.1, readMem, hfail, Bool.false_eq_true, ↓reduceIte]
    · rw [events, Array.toList_push, frame.2.2.1, hevents, Array.toList_push, List.append_assoc]
      rfl
    · rw [show [readEvent, writeEvent] = [readEvent] ++ [writeEvent] by rfl,
        memAccesses_append, hread, hwrite, hfail]
      rfl
    · rw [WritePath, hfail, ite_eq_right (by decide)]
      exact ⟨_, status, frame.2.2.1, written⟩
  · exact withoutSample (old := old) (P := (fun v u => DataPost op compare operand s
    ad.paddress.address.toNat v u ∧
        v = old ∧ WritePath op ad acc compare operand t v u)) (readRegs ▸
      quiet) ⟨⟨readBytes, by simpa only [hfail, ↓reduceIte] using readMem,
      readRegs, readChoice, readCycles, readOutput, [readEvent],
      by simp only [hevents, Array.toList_push], by simpa only [hfail, ↓reduceIte] using hread⟩,
        rfl, by simp [WritePath, hfail]⟩


theorem dataAfterRead {s t : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} {op : MemAtomicOp} {compare operand old : BitVec (8 * n)}
    (readBytes : ∀ i < n,
      s.mem.get? (ad.paddress.address.toNat + i) = some (old.extractLsb' (8 * i) 8))
    (readMem : t.mem = s.mem) (readRegs : t.regs = s.regs) (readChoice : t.choiceState =
        s.choiceState)
    (readCycles : t.cycleCount = s.cycleCount) (readOutput : t.sailOutput = s.sailOutput)
    (readEvents : ∃ ev, t.events = s.events.push ev ∧
      memAccesses [ev] = [(false, ad.paddress.address.toNat, n)])
    (hmm : isMMIO ad.paddress.address.toNat = false)
    (endian : BigEndian acc.acctype t = .ok false (LdstKit.bigEndState t))
    (quiet : Register.SPESampleInFlight.get s.regs = false) :
    Runs (let ret := (do
        let sampled ← readReg Register.SPESampleInFlight
        if sampled then SPESampleLoadStore false acc ad
        pure old : SailM (BitVec (8 * n)))
      if !(result op old compare operand).1 then do
        let be ← BigEndian acc.acctype
        let word := (result op old compare operand).2
        let status ← PhysMemWrite ad n acc none (if be then reverse_endianness word else word)
        let _ ← (if IsFault__2 status then HandleExternalWriteAbort status ad n acc else pure ())
        ret
      else ret) t (DataPost op compare operand s ad.paddress.address.toNat) :=
  (afterReadPath (op := op) (compare := compare) (operand := operand) readBytes readMem
    readRegs readChoice readCycles readOutput readEvents hmm endian quiet).mono
    fun _ _ post => post.1

private theorem finishPlan {n : Nat} {s u t : State} {c : Cfg} {va : BitVec 64} {acc :
    AccessDescriptor}
    {compare operand old : BitVec (8 * n)} {alt : Alt} {pa : Nat} {attrs : Attrs}
    {ng gp : Bool} {walkEvents : List Event}
    (member : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    (okay : alt.outcome = .ok pa attrs ng gp)
    (walk : FrameUpd c.ee s u walkEvents alt.update)
    (walkAccesses : memAccesses walkEvents =
      accessesOf (translate c (memOf s) (accessOf acc true) va) alt.update)
    (data : DataPost acc.modop compare operand u pa old t) :
    AtomicPost c va acc compare operand s old t := by
  obtain ⟨ur, um, ue, uc, uy, uo, _⟩ := walk
  obtain ⟨bytes, memory, regs, choice, cycles, output, evs, events, dataAccesses⟩ := data
  exact ⟨alt, member, pa, attrs, ng, gp, okay, um ▸ bytes, um ▸ memory,
    regs.trans ur, choice.trans uc, cycles.trans uy, output.trans uo,
    walkEvents ++ evs, by rw [events, ue, List.append_assoc],
    by rw [memAccesses_append, walkAccesses, dataAccesses]⟩

/-- The naturally aligned EL0 LSE path on ordinary memory, with GB10's MTE and endianness settings.
The specification preserves the chosen translation leaf update even when a compare suppresses the
write. -/
-- CORE: the atomic byte relation composes one translation, the data read, and the optional write.
def PathAt (aligned : Bool) {n : Nat} (va : BitVec 64) (acc : AccessDescriptor)
    (cmp operand : BitVec (8*n)) (s : State) (old : BitVec (8*n)) (t : State) : Prop :=
  ∃ q u d r e ad request status,
    Frame s q ∧ AArch64_TranslateAddress va acc aligned request q = .ok ad u ∧
    IsFault ad = false ∧ d.events = u.events ∧
    PhysMemRead ad n acc none d = .ok (status, old) r ∧ e.events = r.events ∧
    WritePath acc.modop ad acc cmp operand e old t

abbrev AccessPath {n : Nat} (va : BitVec 64) (acc : AccessDescriptor)
    (cmp operand : BitVec (8*n)) (s : State) (old : BitVec (8*n)) (t : State) : Prop :=
  PathAt true va acc cmp operand s old t

theorem memAtomic_guarded {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (compare operand : BitVec (8 * n)) (I : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (atomic : acc.atomicop = true)
    (noMte : featureAt s.regs .FEAT_MTE2 = false)
    (noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd s.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (guard : ∀ q, Frame s q →
      Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
        q (fun b z => b = false ∧ Frame q z))
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n) :
    Runs (MemAtomic va compare operand acc) s (fun v t =>
      ((IsAligned__1 va (n : Int)) = true → AtomicPost c va acc compare operand s v t) ∧
      PathAt (IsAligned__1 va (n : Int)) va acc compare operand s v t) := by
  unfold MemAtomic
  simp only [narrowWord]
  refine Runs.bind (Runs.assert atomic ?_)
  refine Runs.bind (Runs.assert (by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl) ?_)
  refine Runs.bind (Runs.frameOk (deadWord 1654 (8 * n)) fun _ p f1 => ?_)
  refine Runs.bind (Runs.frameOk (deadWord 1655 (8 * n)) fun _ q f2 => ?_)
  have first := f1.trans f2
  have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mq]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine Runs.bind ((guard q first).mono fun b q' ⟨hb,f3⟩ => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte]
  have f := first.trans f3
  have J : InScope q' va acc c := inScope_same_regs_mem I f.1 f.2.1
  have hm : memOf q' = memOf s := by unfold memOf; rw [f.2.1]
  refine Runs.bind ((recorded (translateAddress J (Or.inl gpr) (IsAligned__1 va (n : Int)) _)).mono
    fun ad u ⟨translation, h⟩ => ?_)
  obtain ⟨alt, member, walkEvents, agree, walk, walkAccesses⟩ := h
  simp only [hm] at member walkAccesses
  obtain ⟨pa, attrs, ng, gp, okay, chunk⟩ := chunks alt member
  rw [okay] at agree
  obtain ⟨_, fault, physical, _, _⟩ := agree
  have good : IsFault ad = false := by unfold IsFault; rw [fault]; rfl
  have start : leafBase acc (translate c (memOf q') (accessOf acc (IsAligned__1 va (n : Int))) va)
    q' = q' := by
    unfold leafBase
    split
    · exact regsAt_data (by rw [gpr]; rfl) _ _
    · rfl
  rw [start] at walk
  have mu : featureAt u.regs .FEAT_MTE2 = false := (walk.1.trans f3.1) ▸ mq
  simp only [good, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mu]) (Runs.pure ?_)))
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label p f5 =>
    Runs.frameOk (FrameOk.undefPMRS label) fun _ d f6 => ?_))
  have fd := f5.trans f6
  have dwalk : FrameUpd c.ee s d walkEvents alt.update := by
    simpa only [List.nil_append] using FrameEv_then_upd f.ev (FrameUpd_then_frame walk fd)
  have sizePositive : 0 < n := by omega
  have dchunk : DataChunk d.mem ad.paddress.address.toNat n := by
    rw [dwalk.2.1, physical]; exact chunk

  refine Runs.bind (Runs.assert (beq_iff_eq.mpr (by
      simp only [Sail.BitVec.length, Int.natCast_mul]; omega)) ?_)
  rw [narrowWord operand]
  refine Runs.bind (runs_map ((recorded (dataRead (acc := acc) sizePositive dchunk)).mono
    fun read r ⟨physicalRead, info⟩ =>
      ?_))
  obtain ⟨readOkay, readBytes, readMem, readRegs, readChoice, readCycles, readOutput, readEvents⟩ :=
      info
  simp only [readOkay, Bool.false_eq_true, ↓reduceIte]
  have rend := bigEndFalse I gpr littleEndian (readRegs.trans dwalk.1)
  refine Runs.bind ⟨false, _, rend, ?_⟩
  -- The endian query leaves memory, registers, and observable events unchanged.
  let e := LdstKit.bigEndState r
  have eframe := frame_bigEndState r
  have er : e.regs = s.regs := eframe.1.trans (readRegs.trans dwalk.1)
  have es : featureAt e.regs .FEAT_MTE_STORE_ONLY = false := er ▸ noStoreOnly
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTEStoreOnlyExt; rw [Exception.isFeatureImplemented_run, es]) (Runs.pure ?_)))
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  -- Reduce the two result representations and finish the physical write branch.
  have hm0 : isMMIO ad.paddress.address.toNat = false := by
    simpa only [Nat.add_zero] using dchunk.1 0 sizePositive
  have eEnd := bigEndFalse I gpr littleEndian er
  have exEvents : ∃ re, e.events = d.events.push re ∧
      memAccesses [re] = [(false, ad.paddress.address.toNat, n)] := by
    rw [eframe.2.2.1]; exact readEvents
  have intermediate : 8 * Sail.Int.toNatChecked (n : Int) = 8 * n := by
    rw [Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast]
  simp only [Sail.BitVec.castWidth_eq, castWord intermediate]
  simpa only [result, modelResultMatcher, Sail.BitVec.length, bind_assoc] using (afterReadPath (op
      := acc.modop) (compare := compare) (operand := operand)
    readBytes (eframe.2.1.trans readMem) (eframe.1.trans readRegs)
    (eframe.2.2.2.1.trans readChoice) (eframe.2.2.2.2.1.trans readCycles)
    (eframe.2.2.2.2.2.1.trans readOutput) exEvents hm0 eEnd (dwalk.1 ▸ I.noSPE)).mono fun old t
      ⟨data, same, written⟩ => by
      rw [physical] at data
      refine ⟨?_, q', u, d, r, e, ad, _, read.1,
        f, translation, good, fd.2.2.1, ?_, eframe.2.2.1, written⟩
      · intro al
        rw [al] at member walkAccesses
        exact finishPlan member okay dwalk walkAccesses data
      rw [same]
      exact physicalRead


theorem memAtomic_path {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (compare operand : BitVec (8 * n)) (I : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (atomic : acc.atomicop = true)
    (noMte : featureAt s.regs .FEAT_MTE2 = false)
    (noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd s.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : IsAligned__1 va (n : Int) = true)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n) :
    Runs (MemAtomic va compare operand acc) s (fun v t =>
      AtomicPost c va acc compare operand s v t ∧ AccessPath va acc compare operand s v t) := by
  have chunks' : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n := by
    rw [aligned]
    exact chunks
  refine (memAtomic_guarded compare operand I gpr atomic noMte noStoreOnly littleEndian size
    ?_ chunks').mono fun v t h => ⟨h.1 aligned, ?_⟩
  · intro q _
    simp only [aligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Runs.pure ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · have path := h.2
    rw [aligned] at path
    exact path

/-- The LSE atomic plan reads at the translated physical address and conditionally
writes there. Both branches retain the single translation's leaf update. -/
theorem memAtomic_plan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (compare operand : BitVec (8 * n)) (I : InScope s va acc c) (A : AtomicAcc acc)
    (noMte : featureAt s.regs .FEAT_MTE2 = false)
    (noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd s.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : IsAligned__1 va (n : Int) = true)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n) :
    Runs (MemAtomic va compare operand acc) s (AtomicPost c va acc compare operand s) :=
  (memAtomic_path compare operand I A.gpr A.atomic noMte noStoreOnly littleEndian size aligned
    chunks).mono fun _ _ post => post.1


end IsaWitness.Std.Mem.Store.Atomic
