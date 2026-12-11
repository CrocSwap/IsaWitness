/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.Arch.Memory.Internal.Atomic
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import all IsaWitness.Std.Model.Regime

/-!
# S3 Atomic Call Obligation (`MemAtomic` / `CallKind.atomic`)

Proves `RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX)` for `MemAtomic`:
- Alignment fault (`!IsAligned__1 va n && !inQuantity16Flag va n`): aborts via `dataAbort_entry_inv` into `ReadAbortDone W sX`.
- Translation fault: aborts via `translateData_fault_taken_mem` + `readAbort_entry` into `ReadAbortDone W sX`.
- Successful read-modify-write (or CAS compare-fail): preserves `ExecInvW W sX` via `takenInv_update_at` and `takenInv_store` (completed-call tags are an explicit premise until the `StorePost` tags amendment).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem inQuantity16_of_aligned1 {va : BitVec 64} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hAl : IsAligned__1 va n = true) :
    inQuantity16 va n := by
  have hal : isAligned va n = true := by
    cases h : isAligned va n
    · have hf := isAligned1_false va n width h
      rw [hf] at hAl; cases hAl
    · rfl
  exact inQuantity16_of_aligned width hal

private theorem page_of_quantity {c : Translate.Cfg} {m : Translate.PhysMem} {acc : Translate.Access}
    {va : BitVec 64} {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    {alt : Translate.Alt} (member : alt ∈ (Translate.translate c m acc va).alts)
    {pa : Nat} {attrs : Translate.Attrs} {nG gp : Bool} (outcome : alt.outcome = .ok pa attrs nG gp) :
    ∀ i < n, (pa + i) / 4096 = pa / 4096 := by
  intro i hi
  have kept := Translate.offsetKept c m acc va alt pa attrs nG gp member outcome
  have inQ := inQuantity16_toNat quantity (by omega) (by omega)
  have dvd : 4096 ∣ 2 ^ Translate.granuleBits c.tgx := by
    have h := Nat.pow_dvd_pow 2 (Translate.granuleBits_ge c.tgx)
    simpa using h
  have off : pa % 4096 = va.toNat % 4096 := by
    rw [← Nat.mod_mod_of_dvd pa dvd, kept, Nat.mod_mod_of_dvd _ dvd]
  have low : va.toNat % 4096 % 16 = va.toNat % 16 := Nat.mod_mod_of_dvd _ (by decide)
  omega

/-- **Atomic call (`MemAtomic`)**: `RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX)` obligation. -/
theorem memAtomic_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} {n : Nat}
    (compare operand : BitVec (8 * n))
    (I : Translate.InScope u va acc c) (A : AtomicAcc acc)
    (memory : MemPremises u) (noStoreOnly : featureAt u.regs .FEAT_MTE_STORE_ONLY = false)
    (littleEndian : LdstKit.bigEnd u.regs = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (chunks : inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n)
    (htags : ∀ old final, MemAtomic va compare operand acc u = .ok old final → final.tags = u.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (MemAtomic va compare operand acc u) := by
  have gpr := A.gpr
  have atomic := A.atomic
  have noMte := memory.noMTE2
  have noLs64 := I.plain.2.2.2.1
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  -- Run the exact MemAtomic step chain while keeping DataPost and abort state memory/tags.
  have hStep :
      (∃ old final, MemAtomic va compare operand acc u = .ok old final ∧
        final.regs = u.regs ∧
        inQuantity16 va n ∧
        ∃ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
          ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧
            (final.mem = Translate.applyUpdate c.ee u.mem alt.update ∨
              ∃ v : BitVec (8 * n), final.mem = storeBytes (Translate.applyUpdate c.ee u.mem alt.update) pa v)) ∨
      (∃ final, MemAtomic va compare operand acc u = .error (.User (.Error_ExceptionTaken ())) final ∧
        ReadAbortDone W sX final) := by
    change NormalOrTakenWith (ReadAbortDone W sX) (MemAtomic va compare operand acc) u _
    unfold MemAtomic
    simp only [narrowWord]
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert atomic (P := fun _ t => t = u) rfl)) ?_
    intro _ t eq; subst t
    have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
      rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert supported (P := fun _ t => t = u) rfl)) ?_
    intro _ t eq; subst t
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1654 (8 * n)) (fun _ _ f => f)))
      fun _ p f1 => ?_
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1655 (8 * n)) (fun _ _ f => f)))
      fun _ q f2 => ?_
    have first := f1.trans f2
    have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (Runs.bind (Runs.ofOk (v := false) (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mq])
        (Runs.pure (P := fun b t => b = false ∧ t = q) ⟨rfl, rfl⟩)))) fun _ t eq => ?_
    obtain ⟨rfl, rfl⟩ := eq
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    have guard := exclusiveAtomicAlignment_run (va := va) (n := n) I.execEL0 I.noA32 I.aa64el0 memory
      gpr A.plain.2 noLs64 (by rw [atomic]; simp) (by omega) first
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run guard) fun fault cut ⟨hFaultEq, nextFrame⟩ => ?_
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
      · apply normalOrTakenWith_of_run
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
          (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mu]) (Runs.pure ?_)))
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Runs.bind (Runs.bind (Runs.occLabel _ fun label p f5 =>
          Runs.frameOk (FrameOk.undefPMRS label) fun _ d f6 => ?_))
        have fd := f5.trans f6
        have dwalk : FrameUpd c.ee u d walkEvents only.update := by
          simpa only [List.nil_append] using f.ev.then_upd (walk.then_frame fd)
        have sizePositive : 0 < n := by omega
        have dchunk : DataChunk d.mem ad.paddress.address.toNat n := by
          rw [dwalk.2.1, physical]; exact chunk
        refine Runs.bind (Runs.assert (beq_iff_eq.mpr (by simp only [Sail.BitVec.length, Int.natCast_mul]; omega)) ?_)
        rw [narrowWord operand]
        refine Runs.bind (runs_map ((dataRead (acc := acc) sizePositive dchunk).mono fun read r info => ?_))
        obtain ⟨readOkay, readBytes, readMem, readRegs, readChoice, readCycles, readOutput, readEvents⟩ := info
        simp only [readOkay, Bool.false_eq_true, ↓reduceIte]
        have rend := bigEndFalse I gpr littleEndian (readRegs.trans dwalk.1)
        refine Runs.bind ⟨false, _, rend, ?_⟩
        let e := LdstKit.bigEndState r
        have eframe := frame_bigEndState r
        have er : e.regs = u.regs := eframe.1.trans (readRegs.trans dwalk.1)
        have es : featureAt e.regs .FEAT_MTE_STORE_ONLY = false := er ▸ noStoreOnly
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
          (by unfold HaveMTEStoreOnlyExt; rw [Exception.isFeatureImplemented_run, es]) (Runs.pure ?_)))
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
          (dataAfterRead (op := acc.modop) (compare := compare) (operand := operand)
            readBytes (eframe.2.1.trans readMem) (eframe.1.trans readRegs)
            (eframe.2.2.2.1.trans readChoice) (eframe.2.2.2.2.1.trans readCycles)
            (eframe.2.2.2.2.2.1.trans readOutput) exEvents hm0 eEnd (dwalk.1 ▸ I.noSPE)).mono fun old final data => by
              rw [physical] at data
              refine ⟨data.2.2.1.trans dwalk.1, hQty, only, hOnlyMem, pa, attrs, ng, gp, okay, ?_⟩
              have hm2 := data.2.1
              rw [dwalk.2.1] at hm2
              cases hF : (Atomic.result acc.modop old compare operand).1
              · simp only [hF, Bool.false_eq_true, ite_false] at hm2
                exact Or.inr ⟨(Atomic.result acc.modop old compare operand).2, hm2⟩
              · simp only [hF, ite_true] at hm2
                exact Or.inl hm2
      · obtain ⟨ad, before, translated, checked, final, taken, hDone⟩ :=
          translateData_fault_taken_mem I (.inl gpr) aligned faults
            (readAbort_entry hW ha64 hI aligned I notFetch) cut f
        exact .inr ⟨final, by rw [bind_okS translated]; simp only [checked, ite_true, bind, EStateM.bind, taken], hDone⟩
    · simp only [ite_true]
      obtain ⟨flt, before, record, shape, access, fBefore⟩ := alignmentFault_record acc cut noLs64
      have fAll := f.trans fBefore
      have hInvB : TakenInv sX before :=
        takenInv_congr (e := u) fAll.2.1 fAll.2.2.2.2.2.2
          (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1).2.2.2.2.2
      obtain ⟨final, taken, hDone⟩ :=
        dataAbort_entry_inv hW ha64 hI va acc notFetch flt before shape access fAll.1 fAll.2.2.2.2.2.2 hInvB
      have hAb : (AlignmentFault acc >>= AArch64_Abort va) cut = .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [bind, EStateM.bind, record, taken]
      refine .inr ⟨final, ?_, hDone⟩
      change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
      rw [EStateM.bind, hAb]
  rcases hStep with ⟨old, final, hok, hregs, hQty, alt, halt, pa, attrs, nG, gp, hAltOk, hmem⟩ | ⟨final, herr, hDone⟩
  · rw [hok]
    refine (runOK2_ok old final).2 ?_
    have hTagEq : final.tags = u.tags := htags old final hok
    obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
    obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
    have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans I.cfg
    let mid : State := { u with mem := Translate.applyUpdate c.ee u.mem alt.update }
    have hmid : TakenInv sX mid := by
      cases hu : alt.update with
      | none => exact takenInv_congr (e := u) (by simp [mid, hu, Translate.applyUpdate]) rfl h6
      | some upd => exact takenInv_update_at h6 hcfgX halt hu rfl (by simp [mid, hu])
    have hInvFinal : TakenInv sX final := by
      rcases hmem with hmemEq | ⟨v, hmemSt⟩
      · exact takenInv_congr (e := mid) hmemEq hTagEq hmid
      · obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate h6 hcfgX (Translate.accessOf acc (IsAligned__1 va n))).2
          alt halt pa attrs nG gp hAltOk
        have hf : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
          unfold Translate.accessOf; rw [gpr]; rfl
        have hw : (Translate.accessOf acc (IsAligned__1 va n)).write = true := by
          unfold Translate.accessOf; rw [gpr]; exact A.write
        have hpage : ∀ i < n, (pa + i) / 4096 = pa / 4096 :=
          page_of_quantity size hQty halt hAltOk
        exact takenInv_store hB hmid hcfgX hf hw h0 ho0 v hpage hTagEq hmemSt
    exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2
      ⟨UserView.Decode.cycleExecReady_sameRegs hregs h1, hregs ▸ h2, hregs ▸ h3, hregs ▸ h4,
       fun va' => (Translate.Proof.cfgAt_regs_only u final va' hregs).trans (h5 va'), hInvFinal⟩,
      hregs ▸ hAgree⟩, hregs ▸ hres⟩
  · rw [herr]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩


end

end IsaWitness.Std.Cycle.Proof
