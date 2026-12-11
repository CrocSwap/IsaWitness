/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
public import IsaWitness.Std.Cycle.Proof.S6Exception
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort

/-!
# Read data aborts with the memory of the abort state

`translateData_fault_taken_with_terminal` hands its abort continuation only `before.regs = s.regs`. For an outcome
measured from the instruction start (`ExceptionOutcomeTaken`, `TakenInv`), the continuation also needs the memory
and tags of the abort state: the faulting walk's own descriptor update applied to `s`'s memory, and `s`'s tags.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public section

/-- **Translation fault with the abort state's memory.** As `translateData_fault_taken_with_terminal`, with the
continuation `DataAbortEntryMem`. -/
theorem translateData_fault_taken_mem {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataAbortEntryMem terminal s va acc c aligned) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  intro cut frame
  have scopeCut := inScope_same_regs_mem scope frame.1 frame.2.1
  obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
    Exception.translateAddress_with_fault_shape scopeCut aligned n
  have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have member' : alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts := by
    simpa only [bytes] using member
  obtain ⟨kind, level, outcome⟩ := faults alt member'
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have fault : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl
  obtain ⟨shape, access⟩ := abi fault
  have notFetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases dataKind with kind | kind <;> rw [kind] <;> rfl
  have base : leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut = cut := by
    unfold leafBase
    split
    · exact regsAt_data notFetch _ _
    · rfl
  rw [base] at walked
  have abortRegs : beforeAbort.regs = s.regs := walked.1.trans frame.1
  have abortMem : beforeAbort.mem = applyUpdate c.ee s.mem alt.update := by rw [walked.2.1, frame.2.1]
  have abortTags : beforeAbort.tags = s.tags := walked.2.2.2.2.2.2.trans frame.2.2.2.2.2.2
  obtain ⟨final, taken, terminalAt⟩ :=
    entry ad.fault beforeAbort shape access abortRegs ⟨alt, member', abortMem⟩ abortTags
  exact ⟨ad, beforeAbort, translated, fault, final, taken, terminalAt⟩

end

end IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

theorem writeFpOK_iff {W : Footprint} : WriteFpOK W ↔
    IsaWitness.Std.Cycle.Proof.S3CensusFpCore.WriteFpOKDedup W ∧ W.Pairwise Disj ∧ W.Nodup := Iff.rfl

/-- A footprint disjoint from entry at both target levels (the strict form) satisfies `WriteFpOK`. -/
theorem writeFpOK_of_strict {W : Footprint}
    (h : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
      (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ (Iesb.entrySub.spe ++ W))).Pairwise Disj ∧
      (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ (Iesb.entrySub.spe ++ W))).Nodup) :
    WriteFpOK W :=
  IsaWitness.Std.Cycle.Proof.S3CensusFpCore.writeFpOK_of_entryDisjoint h

theorem readAbortDone_iff {W : Footprint} {sX tE : State} : ReadAbortDone W sX tE ↔
    Cycle.ExceptionOutcomeTaken W .dataAbort sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t := Iff.rfl

/-- **A data abort from a call state.** From a call state `u` of the instruction started at `sX`
(`ExecInvW W sX u`), an abort state with `u`'s registers and tags whose memory keeps the taken-memory invariant
takes the data abort, ending in `ReadAbortDone W sX`. -/
theorem dataAbort_entry_inv {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc) (bregs : before.regs = u.regs)
    (btags : before.tags = u.tags) (hInvB : Cycle.TakenInv sX before) :
    ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
      ReadAbortDone W sX final := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 h
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨phase, ⟨controls, a64enc⟩, kernel, hIT, _, _⟩ := execW_iff.1 hEW
  obtain ⟨step, security⟩ := (cycleExecReady_iff u).1 phase
  have userB : Debug.UserCtx before := userCtx_congr step.user bregs
  have bfeat : ∀ f, featureAt before.regs f = featureAt u.regs f := fun f => by rw [bregs]
  obtain ⟨action, s', ⟨record, kind, noPa, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs, logMem, logTags⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs ∧ out.mem = s'.mem ∧ out.tags = s'.tags := ⟨_, rfl, rfl, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have entryRegs : entry.regs = u.regs := entryB.trans bregs
  have entryMem : entry.mem = before.mem := logMem.trans same.2.1
  have entryTags : entry.tags = u.tags := logTags.trans (same.2.2.1.trans btags)
  have enabledE (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (Exception.el2Enabled_congr before entry entryB userB.noAArch32Above.2.2).trans
      (abortTarget_el2 _ _ _ is2)
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr step.user entryRegs) (by rw [entryRegs]; exact haltedAt_of_off step.off)
    (by rw [entryRegs]; exact controls.1.2.2.2.2.1) (by rw [entryRegs]; exact controls.2.1)
    target targetLevels enabledE
  have quiet : CatchQuiet entry := by
    have q := catchQuiet_of_off u u step.off (same_refl' u)
    unfold CatchQuiet at *
    rw [entryRegs]
    exact q
  have configuration : EntryLivenessConfig entry.regs := by rw [entryRegs]; exact controls.1
  have liveKind : EntryLivenessKind record.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : EntryReportReadsLength record.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    intro _
    rw [entryRegs]
    rw [thisInstrA64_iff.1 a64enc]
    intro h
    cases h
  obtain ⟨tE, taken⟩ := takeException_el0_taken target record before.regs._PC 0 entry ctx quiet
    (by rw [entryRegs]; exact step.user.el0) configuration (.intro liveKind length noPa)
  refine ⟨tE, ?_, ?_⟩
  · rw [runEq, hact]
    simp only [bind, EStateM.bind, hLog]
    exact taken
  have receipt := ((Iesb.takeException_observed target record before.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) tE taken).2
  have hEL : tE.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hed : (Register._EDSCR.get u.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
  have hInv : Cycle.TakenInv sX entry :=
    Cycle.takenInv_congr entryMem (logTags.trans same.2.2.1) hInvB
  have hfar : reportsFar record.exceptype = true →
      tE.regs.bank_BitVec_64 (Cycle.farOf target) = record.vaddress := by
    intro _
    have hf := (s6_exceptionEntry_far target targetLevels record before.regs._PC 0 entry ctx quiet _ tE taken).1
      (by rw [reports, kind]; rfl) (by rw [kind]; rfl)
    generalize target = el at hf targetLevels ⊢
    rcases targetLevels with rfl | rfl <;> exact hf
  obtain ⟨hWd, hWx, hWn⟩ := hW
  obtain ⟨hd, hn⟩ := hWd target targetLevels
  refine readAbortDone_iff.2 ⟨IsaWitness.Std.Cycle.Proof.S3CensusFpCore.exceptionOutcomeTaken_of_entry_dedup W .dataAbort target targetLevels
    record before.regs._PC 0 sX entry tE (by rw [kind]; rfl) hEL hfar hWx hWn hd hn ha64 (by rw [entryRegs]; exact hAgree)
    (by rw [entryRegs]; exact hres) (Cycle.takenMem_of_inv hInv) receipt, ?_⟩
  exact entry_syncEnd_from target targetLevels record before.regs._PC 0 u entry tE ctx quiet taken
    (by rw [entryRegs]; exact Exception.restore_self _ _) step.off.speIdle step.off.mdscr.1 security
    step.user.noAArch32Above step.user.aa64el0 enabledE hIT hed

/-- **The data-abort continuation at a call state.** From a call state `u` of the instruction started at `sX`
(`ExecInvW W sX u`), an abort state with `u`'s registers and tags and the faulting walk's update applied to `u`'s
memory takes the data abort, ending in `ReadAbortDone W sX`. -/
theorem readAbort_entry {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} (aligned : Bool)
    (scope : Translate.InScope u va acc c) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    Translate.Proof.DataAbortEntryMem (ReadAbortDone W sX) u va acc c aligned := by
  intro fault before shape access bregs ⟨alt, member, bmem⟩ btags
  obtain ⟨hEI, _⟩ := execInvW_iff.1 h
  obtain ⟨hEW, _⟩ := execInv_iff.1 hEI
  obtain ⟨_, _, _, _, hcfgEq, hTI⟩ := execW_iff.1 hEW
  have hcfg : Translate.cfgAt sX va = some c := (hcfgEq va).symm.trans scope.cfg
  have hInvB : Cycle.TakenInv sX before := by
    cases hu : alt.update with
    | none => exact Cycle.takenInv_congr (by rw [bmem, hu]; rfl) btags hTI
    | some upd => exact Cycle.takenInv_update_at hTI hcfg member hu btags (by rw [bmem, hu])
  exact dataAbort_entry_inv hW ha64 h va acc data fault before shape access bregs btags hInvB

/-- **The read data-abort kind.** At a call state `u` of the instruction started at `sX`, a single-quantity data
load (`Mem_read`) whose translation faults takes the data abort, ending in `ReadAbortDone W sX`: the relaxed
outcome measured from `sX` and the cycle end. -/
theorem memRead_fault_entry {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE ∧ ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  exact Translate.Proof.memRead_quantity_fault_taken_with_terminal memory width noHalves
    (Translate.Proof.readAlignmentGuard_of_unordered scope dataAcc memory notOrdered) quantity
    (Translate.Proof.translateData_fault_taken_mem scope dataAcc.data (IsAligned__1 va n) faults
      (readAbort_entry hW ha64 h (IsAligned__1 va n) scope data))

/-- **A successful read keeps `ExecInvW`.** Registers are unchanged; memory is the walk's own update (a flags-only
descriptor update, or none); tags are a premise (the read post does not record them). -/
theorem execInvW_readPost {W : Footprint} {sX u u' : State} (h : ExecInvW W sX u) {va : BitVec 64}
    {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt u va = some c) {n : Nat}
    {v : BitVec (n * 8)} (hpost : Mem.Store.ReadPost u (Translate.translate c (Translate.memOf u) acc va) c.ee n v u')
    (htags : u'.tags = u.tags) : ExecInvW W sX u' := by
  obtain ⟨alt, member, pa, a, g, p, _, hr, hmem, _⟩ := hpost
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 h
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans hcfg
  have hInv : Cycle.TakenInv sX u' := by
    cases hu : alt.update with
    | none => exact Cycle.takenInv_congr (by rw [hmem, hu]; rfl) htags h6
    | some upd => exact Cycle.takenInv_update_at h6 hcfgX member hu htags (by rw [hmem, hu])
  refine execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2,
    hr ▸ h3, hr ▸ h4, fun va' => (Translate.Proof.cfgAt_regs_only u u' va' hr).trans (h5 va'), hInv⟩, hr ▸ hAgree⟩,
    hr ▸ hres⟩

end


end IsaWitness.Std.Cycle.Proof
