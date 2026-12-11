/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.UserView.LocAlg

/-!
# S3 Exclusive Monitor Call Obligations (`exclusivePass`, `setExclusive`)

Proves `RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX)` for:
1. `AArch64_ExclusiveMonitorsPass` (`exclusivePass_runOK2`)
2. `AArch64_SetExclusiveMonitors` (`setExclusive_runOK2`, parametric in `.bBool .__ExclusiveMonitorSet ∈ W`)

Memory-preserving versions of `ExclusiveMonitorTerminal`: every walk descriptor update
is tracked into `TakenInv sX`, and every alignment or translation abort discharges
`ReadAbortDone W sX` via `dataAbort_entry_inv` / `readAbort_entry`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem execInvW_update {W : Footprint} {sX u u' : State} (hI : ExecInvW W sX u)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    (hcfg : Translate.cfgAt u va = some c)
    {alt : Translate.Alt} (halt : alt ∈ (Translate.translate c (Translate.memOf u) acc va).alts)
    (hregs : u'.regs = u.regs) (hmem : u'.mem = Translate.applyUpdate c.ee u.mem alt.update)
    (htags : u'.tags = u.tags) :
    ExecInvW W sX u' := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans hcfg
  have hInv' : TakenInv sX u' := by
    cases hu : alt.update with
    | none =>
      exact takenInv_congr (e := u) (by rw [hmem, hu]; rfl) htags h6
    | some upd =>
      exact takenInv_update_at h6 hcfgX halt hu htags (by rw [hmem, hu])
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2
    ⟨UserView.Decode.cycleExecReady_sameRegs hregs h1, hregs ▸ h2, hregs ▸ h3, hregs ▸ h4,
     fun va' => (Translate.Proof.cfgAt_regs_only u u' va' hregs).trans (h5 va'), hInv'⟩,
    hregs ▸ hAgree⟩, hregs ▸ hres⟩

private theorem execInvW_setExclusiveMonitor {W : Footprint} {sX u : State}
    (hWd : W.Pairwise Exception.Disj) (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    (hI : ExecInvW W sX u) :
    ExecInvW W sX (monitorSetState u) := by
  let fp : Footprint := [Loc.bBool .__ExclusiveMonitorSet]
  let g : Regs → Regs := fun r => Register.__ExclusiveMonitorSet.set true r
  have hfr : Footprint.Frames fp g := by
    intro r
    change (Loc.bBool .__ExclusiveMonitorSet).copy r (Register.__ExclusiveMonitorSet.set true r) = r
    cases r with
    | mk =>
      simp [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool]
      ext k
      by_cases hk : k = .__ExclusiveMonitorSet
      · subst hk; simp [RegMap.set]
      · simp [RegMap.set, hk]
  have disReady : ∀ k ∈ readyLocs, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    decide +kernel
  have disKmc : ∀ k ∈ kmcLocs, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    decide +kernel
  have disTr : ∀ k ∈ ArchFacts.translationControlLocs, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    decide +kernel
  have disEntry : ∀ k ∈ Iesb.entryReadLocs, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    unfold Iesb.entryReadLocs; decide +kernel
  have disExec : ∀ k ∈ execFrameLocs, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    decide +kernel
  have agreeOf : ∀ {ls : List Loc}, (∀ k ∈ ls, LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false) →
      Agree ls u.regs (g u.regs) := by
    intro ls hd k hk
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l hl => by
      simp only [fp, List.mem_singleton] at hl; subst hl; exact hd k hk) u.regs)
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have h1' : CycleExecReady (monitorSetState u) :=
    cycleExecReady_frames_disjoint fp g hfr u
      (fun k hk l hl => by simp only [fp, List.mem_singleton] at hl; subst hl; exact disReady k hk) h1
  have h2' : ExecFrame (monitorSetState u).regs :=
    execFrame_frames_disjoint fp g hfr
      (fun k hk l hl => by simp only [fp, List.mem_singleton] at hl; subst hl; exact disExec k hk) u.regs h2
  have h3' : KernelMaintainedCfg (monitorSetState u).regs :=
    kmc_of_agree (agreeOf disKmc) h3
  have h4' : Register.ShouldAdvanceIT.get (monitorSetState u).regs = false := h4
  have h5' : ∀ va, Translate.cfgAt (monitorSetState u) va = Translate.cfgAt sX va := fun va =>
    (ArchFacts.cfgAtControlLocal u (monitorSetState u) va (agreeOf disTr)).trans (h5 va)
  have h6' : TakenInv sX (monitorSetState u) := takenInv_congr (e := u) rfl rfl h6
  have hAg' : Agree Iesb.entryReadLocs sX.regs (monitorSetState u).regs := fun k hk =>
    LocAlg.agreeAt_trans (hAgree k hk) (agreeOf disEntry k hk)
  have hRes' : W.restore sX.regs (monitorSetState u).regs = sX.regs :=
    Exception.restore_trans hWd _ _ _ hres
      (restore_mono_dup fp W
        (fun l hl => by simp only [fp, List.mem_singleton] at hl; subst hl; exact hMon) hWd u.regs (g u.regs) (hfr u.regs))
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨h1', h2', h3', h4', h5', h6'⟩, hAg'⟩, hRes'⟩

private theorem monitorCheck_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {op : MemOp} {c : Translate.Cfg} {α : Type}
    {next : AddressDescriptor → SailM α}
    (scope : Translate.InScope u va (monitorAccess op u) c) (memory : MemPremises u)
    (security : SecurityEncodingValid u.regs) (bound : n ≤ 16)
    (kNext : ∀ ad u',
      ExecInvW W sX u' →
      (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = monitorAccess op u) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (next ad u')) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (addressCheck op va n next u) := by
  let acc := monitorAccess op u
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := rfl
  unfold addressCheck
  have mk := createAccDescExLDST_run op false false u scope.execEL0 scope.noA32 scope.aa64el0 security scope.aarch64
  simp only [bind, EStateM.bind, mk]
  let prepared := skipState (accSites u.regs) (bumpState 769 u)
  have frame : Frame u prepared := (Store.frame_bump 769 u).trans (frame_skip _ _)
  obtain ⟨fault, cut, hgate, _, effect⟩ := exclusiveAtomicAlignment_run (va := va) (n := n)
    scope.execEL0 scope.noA32 scope.aa64el0 memory gpr rfl noLs64 rfl bound frame
  have atCut := frame.trans effect
  change RunOK2 _ _ _ (EStateM.bind (if (!IsAligned__1 va ↑n) = true then
      AArch64_UnalignedAccessFaults acc va ↑n else pure false) _ prepared)
  rw [EStateM.bind, hgate]
  cases fault
  · simp only [Bool.false_eq_true, ite_false]
    have atTranslation := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad, u', translated, alt, member, _, _, walk, _, faultABI⟩ :=
      Exception.translateAddress_with_fault_shape atTranslation (IsAligned__1 va n) n
    have base : leafBase acc (translate c (memOf cut) (accessOf acc (IsAligned__1 va n)) va) cut = cut := by
      unfold leafBase
      split
      · exact regsAt_data notFetch _ _
      · rfl
    rw [base] at walk
    have hbytes : memOf cut = memOf u := by unfold memOf; rw [atCut.2.1]
    have member' : alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts := by
      simpa only [hbytes] using member
    have hI' : ExecInvW W sX u' :=
      execInvW_update hI scope.cfg member' (walk.1.trans atCut.1)
        (by rw [walk.2.1, atCut.2.1]) (walk.2.2.2.2.2.2.trans atCut.2.2.2.2.2.2)
    dsimp only [acc, monitorAccess] at translated
    simp only [EStateM.bind, translated]
    exact kNext ad u' hI' faultABI
  · simp only [ite_true]
    obtain ⟨flt, before, record, shape, access, fBefore⟩ := alignmentFault_record acc cut noLs64
    have fAll := atCut.trans fBefore
    have hInvB : TakenInv sX before :=
      takenInv_congr (e := u) fAll.2.1 fAll.2.2.2.2.2.2 (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1).2.2.2.2.2
    obtain ⟨final, taken, hDone⟩ :=
      dataAbort_entry_inv hW ha64 hI va acc notFetch flt before shape access fAll.1 fAll.2.2.2.2.2.2 hInvB
    have hAb : (AlignmentFault acc >>= AArch64_Abort va) cut = .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [bind, EStateM.bind, record, taken]
    change RunOK2 _ _ _ (EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut)
    rw [EStateM.bind, hAb]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩

/-- **Exclusive monitor pass (`AArch64_ExclusiveMonitorsPass`)**: `RunOK2` call obligation. -/
theorem exclusivePass_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope u va (monitorAccess .MemOp_STORE u) c)
    (memory : MemPremises u) (security : SecurityEncodingValid u.regs) (bound : n ≤ 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (AArch64_ExclusiveMonitorsPass va n u) := by
  rw [exclusiveMonitorsPass_run]
  refine monitorCheck_runOK2 hW ha64 hI scope memory security bound ?_
  intro ad u' hI' faultABI
  cases hF : IsFault ad
  · simp only [Bool.false_eq_true, ite_false]
    rw [passAt_run]
    dsimp only
    by_cases enabled : (oracleChoiceSource.chooseAt .bool (nextLabel 1680 u') u'.choiceState &&
        ad.memattrs.shareability != .Shareability_NSH) = true
    · rw [ite_eq_left enabled]
      exact (runOK2_ok _ _).2 (execInvW_same (bump_regs _ _ |>.trans (bump_regs _ _))
        (by rfl) (by rfl) hI')
    · rw [ite_eq_right enabled]
      exact (runOK2_ok _ _).2 (execInvW_same (bump_regs _ _) (by rfl) (by rfl) hI')
  · simp only [ite_true]
    obtain ⟨shape, access⟩ := faultABI hF
    have hInvU' := (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI').1).1).2.2.2.2.2
    obtain ⟨final, taken, hDone⟩ :=
      dataAbort_entry_inv hW ha64 hI' va (monitorAccess .MemOp_STORE u) rfl ad.fault u' shape access rfl rfl hInvU'
    simp only [bind, EStateM.bind, taken]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩

/-- **Set exclusive monitors (`AArch64_SetExclusiveMonitors`)**: `RunOK2` call obligation,
parametric in `.bBool .__ExclusiveMonitorSet ∈ W`. -/
theorem setExclusive_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope (monitorSetState u) va (monitorAccess .MemOp_LOAD (monitorSetState u)) c)
    (memory : MemPremises (monitorSetState u)) (security : SecurityEncodingValid (monitorSetState u).regs)
    (bound : n ≤ 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (AArch64_SetExclusiveMonitors va n u) := by
  rw [setExclusiveMonitors_run, setMonitor]
  have wrote : writeReg Register.__ExclusiveMonitorSet true u = .ok () (monitorSetState u) := rfl
  simp only [bind, EStateM.bind, wrote]
  have hI1 := execInvW_setExclusiveMonitor hWd hMon hI
  refine monitorCheck_runOK2 hW ha64 hI1 scope memory security bound ?_
  intro _ u' hI' _
  exact (runOK2_ok () u').2 hI'


end

end IsaWitness.Std.Cycle.Proof
