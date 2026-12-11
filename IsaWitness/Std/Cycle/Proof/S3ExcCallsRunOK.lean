/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
public import IsaWitness.Std.Cycle.Proof.S3SyncEnd
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.Cycle.Proof.S3SyncEnd
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Model.UserView.LocAlg

/-!
# S3 PartTaken: `RunOK2` Call Obligations for the 7 Assigned `Exc` Kinds + SVE/SME

Upgrades all 7 assigned `Exc` call kinds (`branchTargetException`, `fpAccessTrap`,
`softwareBreakpoint`, `callSupervisor`, `checkSupervisorTrap`, `systemAccessTrap`,
`takeException`) plus `EntryLivenessKindExt` (SVE/SME access traps) from their
call-state receipts (`S3ExcCallsTransport`, `S3ExcCallsSveSme`) to
`RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `ReadAbortDone` is the `.dataAbort` case of `ExcTakenDone`. -/
theorem excTakenDone_of_readAbortDone {W : Footprint} {sX tE : State}
    (h : ReadAbortDone W sX tE) : ExcTakenDone W sX tE :=
  ⟨.dataAbort, h.1, h.2⟩

theorem excTakenDone_iff {W : Footprint} {sX tE : State} : ExcTakenDone W sX tE ↔
    ∃ cls, Cycle.ExceptionOutcomeTaken W cls sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t := Iff.rfl

theorem copy_eq_of_restore_disj {l : Loc} {fp : Footprint}
    (hd : ∀ l' ∈ fp, LocAlg.overlap l l' = false) {a b : Regs}
    (hres : fp.restore a b = a) : l.copy b a = a := by
  have h1 := LocAlg.copy_restore_comm hd b a b
  rw [hres, LocAlg.copy_self, hres] at h1
  exact h1

theorem entryFp_disj_shouldAdvanceIT (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    ∀ l ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
  rcases hel with rfl | rfl <;> decide

theorem entryFp_disj_thisInstrEnc (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    ∀ l ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .__ThisInstrEnc) l = false := by
  rcases hel with rfl | rfl <;> decide

/-- Shared bridge: any taken synchronous exception call at `u` (`ExecInvW W sX u`) with an
`Iesb.Receipt` from `u` to `tE`, `CycleEpilogueReady tE`, `reportsFar = false`, and preserved
`_EDSCR` satisfies `ExcTakenDone W sX tE`. -/
theorem excTakenDone_of_receipt {W : Footprint} (hW : WriteFpOK W) {sX u tE : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u)
    {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hEp : CycleEpilogueReady tE)
    (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec ret off u tE)
    (hEdscr : Register._EDSCR.get tE.regs = Register._EDSCR.get u.regs) :
    ExcTakenDone W sX tE := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 h
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨_, ⟨_, a64enc⟩, kernel, hIT, _, hTI⟩ := execW_iff.1 hEW
  obtain ⟨hWd, hWx, hWn⟩ := hW
  obtain ⟨hd, hn⟩ := hWd el hel
  have hEL : tE.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hRestore : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore
      u.regs tE.regs = u.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    exact h6
  have hNoIT_tE : Register.ShouldAdvanceIT.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj (entryFp_disj_shouldAdvanceIT el hel) hRestore
    have hf : tE.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.ShouldAdvanceIT) hc
    change tE.regs.ShouldAdvanceIT = false
    rw [hf]; exact hIT
  have hA64_tE : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
    have hc := copy_eq_of_restore_disj (entryFp_disj_thisInstrEnc el hel) hRestore
    have hf : tE.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.__ThisInstrEnc) hc
    change tE.regs.__ThisInstrEnc = .__A64
    rw [hf]; exact thisInstrA64_iff.1 a64enc
  obtain ⟨t, hSyncEnd, hEdT⟩ := syncEnd_of_epilogueReady tE hEp hNoIT_tE (Or.inl hA64_tE)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases kernel.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdFinal : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdT, hEdscr]
    exact hEdU
  refine ⟨ExceptionClass.ofException rec.exceptype, ?_, t, hSyncEnd, hEdFinal⟩
  exact IsaWitness.Std.Cycle.Proof.S3CensusFpCore.exceptionOutcomeTaken_of_entry_dedup W (ExceptionClass.ofException rec.exceptype) el hel
    rec ret off sX u tE rfl hEL (fun hf => by rw [hNoFar] at hf; cases hf) hWx hWn hd hn ha64 hAgree hres
    (Cycle.takenMem_of_inv hTI) hRec

theorem encNeT16_of_execInvW {W : Footprint} {sX u : State} (h : ExecInvW W sX u) :
    u.regs.__ThisInstrEnc ≠ .__T16 := by
  have hA64 := (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1).2.1.2
  rw [thisInstrA64_iff.1 hA64]
  intro hEq; cases hEq

theorem runOK2_taken {W : Footprint} {sX tE : State} (h : ExcTakenDone W sX tE) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error (.User (.Error_ExceptionTaken ())) tE : EStateM.Result (Sail.Error exception) State Unit) :=
  (runOK2_user (.Error_ExceptionTaken ()) tE).2
    ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using h⟩

/-- 1. `AArch64_BranchTargetException`: `RunOK2` call obligation. -/
theorem branchTargetException_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (va : BitVec 52) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_BranchTargetException va u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, _, hEdscr⟩ :=
    branchTargetException_call_from_s va u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h)
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- 2. `AArch64_AdvSIMDFPAccessTrap`: `RunOK2` call obligation. -/
theorem fpAccessTrap_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (target : BitVec 2)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_AdvSIMDFPAccessTrap target u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, _, hEdscr⟩ :=
    fpAccessTrap_call_from_s target u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h) hTarget
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- 3. `AArch64_SoftwareBreakpoint`: `RunOK2` call obligation. -/
theorem softwareBreakpoint_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (imm : BitVec 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_SoftwareBreakpoint imm u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, _, hEdscr⟩ :=
    softwareBreakpoint_call_from_s imm u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h)
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- 4. `AArch64_CallSupervisor`: `RunOK2` call obligation. -/
theorem callSupervisor_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (imm : BitVec 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_CallSupervisor imm u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, _, hEdscr⟩ :=
    callSupervisor_call_from_s imm u hEW.1 hEW.2.1.1 hEW.2.1.2
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- 5. `AArch64_CheckForSVCTrap`: `RunOK2` call obligation (both `.ok` and trapped `.error` arms). -/
theorem checkSupervisorTrap_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (imm : BitVec 16) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_CheckForSVCTrap imm u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  rcases checkSupervisorTrap_call_from_s imm u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h) with
    ⟨t, hrun, hSame, _⟩ | ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩
  · rw [hrun]
    exact (runOK2_ok () t).2 (execInvW_same hSame.1 hSame.2.1 hSame.2.2.1 h)
  · rw [hrun]
    exact runOK2_taken (excTakenDone_of_receipt hW ha64 h (Or.inr rfl) hEp hNoFar hRec hEdscr)

/-- 6. `AArch64_SystemAccessTrap`: `RunOK2` call obligation. -/
theorem systemAccessTrap_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) (target : BitVec 2) (ec : Int)
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_SystemAccessTrap target ec u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have hel : target = 1#2 ∨ target = 2#2 := hTarget.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩ :=
    systemAccessTrap_call_from_s target ec u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h) hEc hTarget
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)

/-- 7. `AArch64_TakeException` (widened to `EntryLivenessKindExt`, covering standard kinds + SVE/SME):
`RunOK2` call obligation. -/
theorem takeException_ext_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (hTarget : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled u).1 = true))
    (hKindL : EntryLivenessKindExt rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hNoWritesFar : (ExceptionClass.ofException rec.exceptype).writesFar = false) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_TakeException el rec ret off u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have hel : el = 1#2 ∨ el = 2#2 := hTarget.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, hrun, hEp, hRec, _, hEdscr⟩ :=
    takeException_call_from_s_ext el rec ret off u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h)
      hTarget hKindL hNoPa hNoWritesFar
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 h hel hEp hNoFar hRec hEdscr)


end

end IsaWitness.Std.Cycle.Proof
