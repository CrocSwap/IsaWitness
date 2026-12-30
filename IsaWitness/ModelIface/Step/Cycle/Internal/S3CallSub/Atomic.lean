/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryLoadTerminal
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross

/-!
# S3 V2 `callSub` Step-layer atomic call (`MemAtomic`, D1029)

Ports v10 `S3AtomicCall.lean` with abstract `{Done : State → Prop}` callbacks so
`Cycle/Proof/S3V2/CallSub.lean` instantiates `Done := ExcTakenDone W sX` with zero `ArmFull`
unfolding (C9).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3CallSub
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem inQuantity16_of_aligned1 {va : BitVec 64} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hAl : IsAligned__1 va n = true) :
    inQuantity16 va n := by
  have hal : isAligned va n = true := by
    cases h : isAligned va n
    · have hf := isAligned1_false va n width h
      rw [hf] at hAl; cases hAl
    · rfl
  exact inQuantity16_of_aligned width hal

private def NormalOrTaken {α : Type} (Done : State → Prop) (m : SailM α) (s : State)
    (P : α → State → Prop) : Prop :=
  (∃ v t, m s = .ok v t ∧ P v t) ∨
  (∃ final, m s = .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)

private theorem not_of_run {α : Type} {Done : State → Prop} {m : SailM α} {s : State}
    {P : α → State → Prop} (h : Runs m s P) : NormalOrTaken Done m s P :=
  .inl h

private theorem not_bind {α β : Type} {Done : State → Prop} {m : SailM α} {f : α → SailM β}
    {s : State} {P : α → State → Prop} {Q : β → State → Prop}
    (hm : NormalOrTaken Done m s P) (hf : ∀ v t, P v t → NormalOrTaken Done (f v) t Q) :
    NormalOrTaken Done (m >>= f) s Q := by
  rcases hm with ⟨v, t, hrun, hp⟩ | ⟨final, hrun, hD⟩
  · have hbind : (m >>= f) s = f v t := by
      show EStateM.bind m f s = _; unfold EStateM.bind; rw [hrun]
    rcases hf v t hp with ⟨w, t', hr', hq⟩ | ⟨final, hr', hD⟩
    · exact .inl ⟨w, t', hbind.trans hr', hq⟩
    · exact .inr ⟨final, hbind.trans hr', hD⟩
  · refine .inr ⟨final, ?_, hD⟩
    show EStateM.bind m f s = _; unfold EStateM.bind; rw [hrun]

/-- Step-layer `MemAtomic va compare operand acc u`. -/
theorem memAtomic_step {Done : State → Prop} {u : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} {n : Nat}
    (compare operand : BitVec (8 * n))
    (I : Translate.InScope u va acc c) (A : AtomicAcc acc)
    (memory : MemPremises u) (noStoreOnly : featureAt u.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd u.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (chunks : inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n)
    (hAlign : ∀ before, before.regs = u.regs → before.mem = u.mem → before.tags = u.tags →
      ∃ final, (AlignmentFault acc >>= AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)
    (hAbort : ∀ (before : State) (alt : Translate.Alt) (fault : FaultRecord),
      alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts →
      before.regs = u.regs → before.mem = Translate.applyUpdate c.ee u.mem alt.update →
      before.tags = u.tags →
      Exception.TranslationFaultShape fault → fault.access = acc →
      ∃ final, AArch64_Abort va fault before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) :
    (∃ old final, MemAtomic va compare operand acc u = .ok old final ∧
      final.regs = u.regs ∧ inQuantity16 va n ∧
      ∃ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧
          (final.mem = Translate.applyUpdate c.ee u.mem alt.update ∨
            ∃ v : BitVec (8 * n),
              final.mem = storeBytes (Translate.applyUpdate c.ee u.mem alt.update) pa v)) ∨
    (∃ final, MemAtomic va compare operand acc u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) := by
  have gpr := A.gpr
  have atomic := A.atomic
  have noMte := memory.noMTE2
  have noLs64 := I.plain.2.2.2.1
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  change NormalOrTaken Done (MemAtomic va compare operand acc) u _
  unfold MemAtomic
  simp only [narrowWord]
  refine not_bind (not_of_run (Runs.assert atomic (P := fun _ t => t = u) rfl)) ?_
  intro _ t eq; subst t
  have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine not_bind (not_of_run (Runs.assert supported (P := fun _ t => t = u) rfl)) ?_
  intro _ t eq; subst t
  refine not_bind (not_of_run (Runs.frameOk (deadWord 1654 (8 * n)) (fun _ _ f => f)))
    fun _ p f1 => ?_
  refine not_bind (not_of_run (Runs.frameOk (deadWord 1655 (8 * n)) (fun _ _ f => f)))
    fun _ q f2 => ?_
  have first := f1.trans f2
  have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
  refine not_bind (not_of_run
    (Runs.bind (Runs.ofOk (v := false) (by unfold HaveMTE2Ext; rw [isFeatureImplemented_run, mq])
      (Runs.pure (P := fun b t => b = false ∧ t = q) ⟨rfl, rfl⟩)))) fun _ t eq => ?_
  obtain ⟨rfl, rfl⟩ := eq
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have guard := exclusiveAtomicAlignment_run (va := va) (n := n) I.execEL0 I.noA32 I.aa64el0 memory
    gpr A.plain.2 noLs64 (by rw [atomic]; simp) (by omega) first
  refine not_bind (not_of_run guard) fun fault cut ⟨hFaultEq, nextFrame⟩ => ?_
  have f := first.trans nextFrame
  cases fault
  · simp only [Bool.false_eq_true, ite_false]
    have hQty : inQuantity16 va n := by
      cases hAl : IsAligned__1 va n
      · simp only [hAl, Bool.not_false, Bool.true_and] at hFaultEq
        have hFlag : inQuantity16Flag va n = true := by
          cases hf : inQuantity16Flag va n <;> simp [hf] at hFaultEq ⊢
        exact (inQuantity16Flag_iff va n).1 hFlag
      · exact inQuantity16_of_aligned1 size hAl
    let aligned := IsAligned__1 va n
    have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [gpr]; rfl
    rcases dataTranslation_cases c (memOf u) (accessOf acc aligned) va noFetch with
      ⟨only, pa, attrs, ng, gp, singleton, okay⟩ | faults
    · apply not_of_run
      have J : InScope cut va acc c := inScope_same_regs_mem I f.1 f.2.1
      have hm : memOf cut = memOf u := by unfold memOf; rw [f.2.1]
      refine Runs.bind ((translateAddress J (Or.inl gpr) aligned _).mono fun ad u1 h => ?_)
      obtain ⟨alt, member, walkEvents, agree, walk, _⟩ := h
      rw [hm, singleton, List.mem_singleton] at member
      subst alt
      have hOnlyMem : only ∈ (translate c (memOf u) (accessOf acc aligned) va).alts := by
        rw [singleton]; exact List.mem_singleton_self _
      have chunk := chunks hQty only hOnlyMem pa attrs ng gp okay
      rw [okay] at agree
      obtain ⟨_, faultInfo, physical, _, _⟩ := agree
      have good : IsFault ad = false := by unfold IsFault; rw [faultInfo]; rfl
      have start : leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut = cut := by
        unfold leafBase
        split
        · exact regsAt_data notFetch _ _
        · rfl
      rw [start] at walk
      have mu : featureAt u1.regs .FEAT_MTE2 = false := (walk.1.trans f.1) ▸ noMte
      simp only [good, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
        (by unfold HaveMTE2Ext; rw [isFeatureImplemented_run, mu]) (Runs.pure ?_)))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.occLabel _ fun label p f5 =>
        Runs.frameOk (FrameOk.undefPMRS label) fun _ d f6 => ?_))
      have fd := f5.trans f6
      have dwalk : FrameUpd c.ee u d walkEvents only.update := by
        simpa only [List.nil_append] using f.ev.then_upd (walk.then_frame fd)
      have sizePositive : 0 < n := by omega
      have dchunk : DataChunk d.mem ad.paddress.address.toNat n := by
        rw [dwalk.2.1, physical]; exact chunk
      refine Runs.bind (Runs.assert (beq_iff_eq.mpr
        (by simp only [Sail.BitVec.length, Int.natCast_mul]; omega)) ?_)
      rw [narrowWord operand]
      refine Runs.bind (runs_map ((dataRead (acc := { acc with relsc := false })
        sizePositive dchunk).mono
        fun read r info => ?_))
      obtain ⟨readOkay, readBytes, readMem, readRegs, readChoice, readCycles, readOutput,
        readEvents⟩ := info
      simp only [readOkay, Bool.false_eq_true, ↓reduceIte]
      have rend := bigEndFalse I gpr littleEndian (readRegs.trans dwalk.1)
      refine Runs.bind ⟨false, _, rend, ?_⟩
      let e := LdstKit.bigEndState r
      have eframe := frame_bigEndState r
      have er : e.regs = u.regs := eframe.1.trans (readRegs.trans dwalk.1)
      have es : featureAt e.regs .FEAT_MTE_STORE_ONLY = false := er ▸ noStoreOnly
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
        (by unfold HaveMTEStoreOnlyExt; rw [isFeatureImplemented_run, es]) (Runs.pure ?_)))
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hm0 : isMMIO ad.paddress.address.toNat = false := by
        simpa only [Nat.add_zero] using dchunk.1 0 sizePositive
      have eEnd := bigEndFalse I gpr littleEndian er
      have exEvents : ∃ re, e.events = d.events.push re ∧
          memAccesses [re] = [(false, ad.paddress.address.toNat, n)] := by
        rw [eframe.2.2.1]; exact readEvents
      have intermediate : 8 * Sail.Int.toNatChecked (n : Int) = 8 * n := by
        rw [Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast]
      simp only [Sail.BitVec.castWidth_eq, castWord intermediate]
      simpa only [Atomic.result, modelResultMatcher, Sail.BitVec.length, bind_assoc] using
        (IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.dataAfterRead (op := acc.modop) (compare := compare) (operand := operand)
          readBytes (eframe.2.1.trans readMem) (eframe.1.trans readRegs)
          (eframe.2.2.2.1.trans readChoice) (eframe.2.2.2.2.1.trans readCycles)
          (eframe.2.2.2.2.2.1.trans readOutput) exEvents hm0 eEnd (dwalk.1 ▸ I.noSPE)).mono
          fun old final data => by
            rw [physical] at data
            refine ⟨data.2.2.1.trans dwalk.1, hQty, only, hOnlyMem, pa, attrs, ng, gp, okay, ?_⟩
            have hm2 := data.2.1
            rw [dwalk.2.1] at hm2
            cases hF : (Atomic.result acc.modop old compare operand).1
            · simp only [hF, Bool.false_eq_true, ite_false] at hm2
              exact Or.inr ⟨(Atomic.result acc.modop old compare operand).2, hm2⟩
            · simp only [hF, ite_true] at hm2
              exact Or.inl hm2
    · have J : InScope cut va acc c := inScope_same_regs_mem I f.1 f.2.1
      obtain ⟨ad, u1, translated, alt, member, _, agree, walk, _, faultABI⟩ :=
        translateAddress_with_fault_shape J aligned (Sail.BitVec.length operand)
      have hbytes : memOf cut = memOf u := by unfold memOf; rw [f.2.1]
      have member' : alt ∈ (translate c (memOf u) (accessOf acc aligned) va).alts := by
        simpa only [hbytes] using member
      have hF : IsFault ad = true := by
        obtain ⟨fr, lvl, hfr⟩ := faults alt member'
        rw [hfr] at agree
        unfold IsFault; rw [agree.2.1]; cases fr <;> rfl
      have start : leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut = cut := by
        unfold leafBase
        split
        · exact regsAt_data notFetch _ _
        · rfl
      rw [start] at walk
      obtain ⟨shape, access⟩ := faultABI hF
      obtain ⟨final, taken, hDone⟩ := hAbort u1 alt ad.fault member' (walk.1.trans f.1)
        (by rw [walk.2.1, f.2.1]) (walk.2.2.2.2.2.2.trans f.2.2.2.2.2.2) shape access
      right
      refine ⟨final, ?_, hDone⟩
      rw [bind_okS translated]
      simp only [hF, ite_true, bind, EStateM.bind, taken]
  · simp only [ite_true]
    obtain ⟨final, hAb, hDone⟩ := hAlign cut f.1 f.2.1 f.2.2.2.2.2.2
    right
    refine ⟨final, ?_, hDone⟩
    change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
    rw [EStateM.bind, hAb]

end IsaWitness.ModelIface.Step.S3CallSub
