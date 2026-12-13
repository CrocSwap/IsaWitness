/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime

namespace IsaWitness.Std.Mem.Store.Atomic
set_option autoImplicit false

/-- An exclusive or atomic EL0 access faults on an unaligned crossing of its LSE2 quantity. -/
public theorem exclusiveAtomicAlignment_run {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {n : Nat}
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (memory : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR) (noRcw : acc.rcw = false) (noLs64 : acc.ls64 = false)
    (kind : (acc.exclusive || acc.atomicop) = true) (bound : n ≤ 16) (frame : Frame s t) :
    Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = (!IsAligned__1 va n && !inQuantity16Flag va n) ∧ Frame t u) := by
  cases aligned : IsAligned__1 va n
  · have atCut : MemPremises t :=
      ⟨frame.1 ▸ memory.lse2, frame.1 ▸ memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s el0) frame.1).trans memory.noAlignCheck⟩
    simpa only [aligned, Bool.not_false, ite_true, Bool.true_and, kind] using
      (unalignedLse2_run (s := t) (va := va) (n := n) (frame.1.symm ▸ el0) (frame.1.symm ▸ no32)
        (frame.1.symm ▸ aa64) atCut gpr noRcw noLs64 bound)
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact Runs.pure ⟨rfl, Frame.refl t⟩


set_option maxHeartbeats 3000000 in
public theorem memAtomic_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (compare operand : BitVec (8 * n)) (I : InScope s va acc c) (A : AtomicAcc acc)
    (memory : MemPremises s) (noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd s.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → DataChunk (applyUpdate c.ee s.mem alt.update) pa n)
    (entry : DataAbortEntry s acc) :
    (∃ old final, MemAtomic va compare operand acc s = .ok old final ∧ final.regs = s.regs) ∨
      ∃ final, MemAtomic va compare operand acc s = .error (.User (.Error_ExceptionTaken ())) final
          :=
        by
  change NormalOrTaken _ _ (fun _ final => final.regs = s.regs)
  have gpr := A.gpr
  have atomic := A.atomic
  have noMte := memory.noMTE2
  have noLs64 := I.plain.2.2.2.1
  unfold MemAtomic
  simp only [narrowWord]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.assert atomic (P := fun _ t => t = s) rfl))
      ?_
  intro _ t eq
  subst t
  have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.assert supported (P := fun _ t => t = s) rfl)) ?_
  intro _ t eq
  subst t
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.frameOk (deadWord 1654 (8 * n)) (fun _ _ f => f)))
    fun _ p f1 => ?_
  refine normalOrTaken_bind
      (normalOrTaken_of_run (Runs.frameOk (deadWord 1655 (8 * n)) (fun _ _ f => f)))
    fun _ q f2 => ?_
  have first := f1.trans f2
  have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.bind (Runs.ofOk (v := false) (by unfold HaveMTE2Ext; rw
                                        [Exception.isFeatureImplemented_run, mq])
      (Runs.pure (P := fun b t => b = false ∧ t = q) ⟨rfl, rfl⟩)))) fun _ t eq => ?_
  obtain ⟨rfl, rfl⟩ := eq
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have guard := exclusiveAtomicAlignment_run (va := va) (n := n) I.execEL0 I.noA32 I.aa64el0 memory
    gpr A.plain.2 noLs64 (by rw [atomic]; simp) (by omega) first
  refine normalOrTaken_bind (normalOrTaken_of_run guard) fun fault cut ⟨_, nextFrame⟩ => ?_
  have f := first.trans nextFrame
  cases fault
  · simp only [Bool.false_eq_true, ite_false]
    let aligned := IsAligned__1 va n
    have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [gpr]; rfl
    rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
      ⟨only, pa, attrs, ng, gp, singleton, okay⟩ | faults
    · apply normalOrTaken_of_run
      have J : InScope cut va acc c := inScope_same_regs_mem I f.1 f.2.1
      have hm : memOf cut = memOf s := by unfold memOf; rw [f.2.1]
      refine Runs.bind ((translateAddress J (Or.inl gpr) aligned _).mono fun ad u h => ?_)
      obtain ⟨alt, member, walkEvents, agree, walk, _⟩ := h
      rw [hm, singleton, List.mem_singleton] at member
      subst alt
      have chunk := chunks only (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp
          okay
      rw [okay] at agree
      obtain ⟨_, faultInfo, physical, _, _⟩ := agree
      have good : IsFault ad = false := by unfold IsFault; rw [faultInfo]; rfl
      have start : leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut = cut := by
        unfold leafBase
        split
        · exact regsAt_data (by rw [gpr]; rfl) _ _
        · rfl
      rw [start] at walk
      have mu : featureAt u.regs .FEAT_MTE2 = false := (walk.1.trans f.1) ▸ noMte
      simp only [good, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
        (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mu]) (Runs.pure ?_)))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.occLabel _ fun label p f5 =>
        Runs.frameOk (FrameOk.undefPMRS label) fun _ d f6 => ?_))
      have fd := f5.trans f6
      have dwalk : FrameUpd c.ee s d walkEvents only.update := by
        simpa only [List.nil_append] using f.ev.then_upd (walk.then_frame fd)
      have sizePositive : 0 < n := by omega
      have dchunk : DataChunk d.mem ad.paddress.address.toNat n := by
        rw [dwalk.2.1, physical]; exact chunk

      refine Runs.bind
          (Runs.assert (beq_iff_eq.mpr (by simp only [Sail.BitVec.length,
                                                      Int.natCast_mul]; omega)) ?_)
      rw [narrowWord operand]
      refine Runs.bind
          (runs_map ((dataRead (acc := acc) sizePositive dchunk).mono fun read r info => ?_))
      obtain ⟨readOkay, readBytes, readMem, readRegs, readChoice, readCycles, readOutput,
              readEvents⟩ :=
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
        (by unfold HaveMTEStoreOnlyExt; rw [Exception.isFeatureImplemented_run,
                                            es]) (Runs.pure ?_)))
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
      simpa only [result, modelResultMatcher, Sail.BitVec.length,
                  bind_assoc] using (dataAfterRead (op := acc.modop) (compare := compare)
                      (operand := operand)
        readBytes (eframe.2.1.trans readMem) (eframe.1.trans readRegs)
        (eframe.2.2.2.1.trans readChoice) (eframe.2.2.2.2.1.trans readCycles)
        (eframe.2.2.2.2.2.1.trans readOutput) exEvents hm0 eEnd (dwalk.1 ▸ I.noSPE)).mono fun old t
        data => by
          rw [physical] at data
          exact data.2.2.1.trans dwalk.1
    · obtain ⟨ad, before, translated, checked, final, taken⟩ :=
        translateGpr_fault_taken I gpr aligned faults entry cut f
      exact .inr ⟨final, by rw [bind_okS translated]; simp only [checked, ite_true, bind,
                  EStateM.bind, taken]⟩
  · obtain ⟨final,
            taken⟩ := alignmentAbort_taken acc va noLs64 (fun address fault before shape access
                                                          same => entry address fault before shape
                                                            access (same.trans f.1))
    refine .inr ⟨final, ?_⟩
    simp only [ite_true]
    change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
    rw [EStateM.bind, taken]

end IsaWitness.Std.Mem.Store.Atomic
