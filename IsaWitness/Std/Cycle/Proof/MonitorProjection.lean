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

public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem execInvP_monitorSet {W : Footprint} {sX u : State}
    (hWd : W.Pairwise Exception.Disj) (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    (hI : ExecInvP W sX u) : ExecInvP W sX (monitorSetState u) := by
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
  have dis : ∀ k ∈ userLocs, ∀ l ∈ fp, LocAlg.overlap k l = false := by
    unfold fp userLocs; decide
  exact ⟨execInvW_setExclusiveMonitor hWd hMon hI.1, fun k hk =>
    LocAlg.agreeAt_trans (hI.2 k hk) (agree_of_disjointP hfr dis u.regs k hk)⟩

private theorem monitorCheck_projection {W : Footprint} {sX u : State} (hI : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {op : MemOp} {c : Translate.Cfg} {α : Type}
    {next : AddressDescriptor → SailM α}
    (scope : Translate.InScope u va (monitorAccess op u) c) (memory : MemPremises u)
    (security : SecurityEncodingValid u.regs) (bound : n ≤ 16)
    (kNext : ∀ ad u', ExecInvP W sX u' →
      (IsFault ad = true → TranslationFaultShape ad.fault ∧ ad.fault.access = monitorAccess op u) →
      RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
        (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX) (next ad u')) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (addressCheck op va n next u) := by
  let acc := monitorAccess op u
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := rfl
  have hw := (execInv_iff.1 (execInvW_iff.1 hI.1).1).1
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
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
      execInvW_update hI.1 scope.cfg member' (walk.1.trans atCut.1)
        (by rw [walk.2.1, atCut.2.1]) (walk.2.2.2.2.2.2.trans atCut.2.2.2.2.2.2)
    dsimp only [acc, monitorAccess] at translated
    simp only [EStateM.bind, translated]
    exact kNext ad u' ⟨hI', by rw [walk.1, atCut.1]; exact hI.2⟩ faultABI
  · simp only [ite_true]
    obtain ⟨final, hAb, ep, proj⟩ := alignmentAbort_taken_with_terminal acc va noLs64
      (abort_projection_terminal hw notFetch cut atCut.1)
    change RunOK2 _ _ _ (EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut)
    rw [EStateM.bind, hAb]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hI)⟩⟩
theorem exclusivePass_projection {W : Footprint} {sX u : State}
    (hI : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope u va (monitorAccess .MemOp_STORE u) c)
    (memory : MemPremises u) (security : SecurityEncodingValid u.regs) (bound : n ≤ 16) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (AArch64_ExclusiveMonitorsPass va n u) := by
  rw [exclusiveMonitorsPass_run]
  refine monitorCheck_projection hI scope memory security bound ?_
  intro ad u' hI' faultABI
  cases hF : IsFault ad
  · simp only [Bool.false_eq_true, ite_false]
    rw [passAt_run]
    dsimp only
    by_cases enabled : (oracleChoiceSource.chooseAt .bool (nextLabel 1680 u') u'.choiceState &&
        ad.memattrs.shareability != .Shareability_NSH) = true
    · rw [ite_eq_left enabled]
      exact (runOK2_ok _ _).2 (execInvP_same (bump_regs _ _ |>.trans (bump_regs _ _))
        (by rfl) (by rfl) hI')
    · rw [ite_eq_right enabled]
      exact (runOK2_ok _ _).2 (execInvP_same (bump_regs _ _) (by rfl) (by rfl) hI')
  · simp only [ite_true]
    obtain ⟨shape, access⟩ := faultABI hF
    have hw := (execInv_iff.1 (execInvW_iff.1 hI'.1).1).1
    obtain ⟨final, taken, ep, proj⟩ :=
      abort_projection_terminal hw (acc := monitorAccess .MemOp_STORE u) rfl u' rfl va ad.fault u'
        shape access rfl
    simp only [bind, EStateM.bind, taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hI')⟩⟩

theorem setExclusive_projection {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    {sX u : State} (hI : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope (monitorSetState u) va (monitorAccess .MemOp_LOAD (monitorSetState u)) c)
    (memory : MemPremises (monitorSetState u)) (security : SecurityEncodingValid (monitorSetState u).regs)
    (bound : n ≤ 16) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (AArch64_SetExclusiveMonitors va n u) := by
  rw [setExclusiveMonitors_run, setMonitor]
  have wrote : writeReg Register.__ExclusiveMonitorSet true u = .ok () (monitorSetState u) := rfl
  simp only [bind, EStateM.bind, wrote]
  have hI1 := execInvP_monitorSet hWd hMon hI
  refine monitorCheck_projection hI1 scope memory security bound ?_
  intro _ u' hI' _
  exact (runOK2_ok () u').2 hI'


end

end IsaWitness.Std.Cycle.Proof
