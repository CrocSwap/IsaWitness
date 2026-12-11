/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
public import IsaWitness.Std.Cycle.Proof.S3WaitPremises
import all IsaWitness.Std.Cycle.Proof.S3WaitPremises
public import IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome
public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Std.Cycle.Proof.S3TakenCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenCensus
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Forms.System.HaltControl
public import IsaWitness.Std.Forms.System.DsbBody
public import IsaWitness.Std.Cycle.Proof.S3El3Traps
public import IsaWitness.Std.Arch.SysTableFpModel
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3SpAlign
public import IsaWitness.Std.Cycle.Proof.S3AlignAbort
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.Cycle.Proof.S3StoreCross
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
public import IsaWitness.Std.Cycle.Proof.S3StraddleCall
public import IsaWitness.Std.Cycle.Proof.S3ReadPOrdered
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
public import IsaWitness.Std.Cycle.Proof.S3StxrCall
public import IsaWitness.Std.Cycle.Proof.S3AtomicCall
public import IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
public import IsaWitness.Std.Cycle.Proof.S3GcsUnreachable
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
public import IsaWitness.Std.Cycle.Proof.S3ReadExclusive
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
public import IsaWitness.Std.Cycle.Proof.S3ReadPairCross
public import IsaWitness.Std.Cycle.Proof.S3GapReadSimdMid

/-!
# S3 Part (d): `PartTaken` assembly with explicit type-generated gap list

Assembles `PartTaken` (`S3Parts`) from the landed components on `main`:
- Prefix invariant & program induction (`S3TerminalCallStrict.prog_runOK_execInvTS`: the strict terminal-call
  twin of `S3ExecInv.prog_runOK_execInv`, so `Call.sys (.writePState ..)` may end a form in the weak invariant)
- All 7 landed exception call obligations (`S3ExcCallsRunOK`: BTI, FP trap, BRK, SVC, SVC trap,
  system access trap, and `TakeException` for standard + SVE/SME/LDST64BTrap kinds)
- All landed memory read, store, ordered-store, SIMD-store, byte-cross, STXR, atomic, exclusive,
  and GCS-unreachability obligations (`S3ReadAbort`, `S3ReadCross`, `S3StoreCall`, `S3StoreCross`,
  `S3StoreSimd`, `S3StoreOrdered`, `S3StoreOrderedCross`, `S3StoreByteCross`, `S3StxrCall`,
  `S3AtomicCall`, `S3ExclusiveCall`, `S3GcsUnreachable`)
- Timed-wait call obligations (`S3TimedWaitCall`: WFET/WFIT)
- Event barriers (`Call.barrier`, `Call.barrierExt`), discharged directly here
- Census interface (`PartTakenCensusOK` / `PartTakenInventoryCensus`), aligned with `ct-1`'s
  `S3Census` using `W' := w.effects.writes.insert (.bInt .SEE)` and transported to the signed
  `PartTaken` footprint `w.effects.writes ++ [.bInt .SEE]`

Every remaining open piece (census, per-program draw safety `Prog.DrawsSafe`,
`ReachExec` → `ExecInv`, EL3 trap disjuncts, `StorePost` tags, EL0 `EndOfInstruction ()`,
sys rows 5–8 (non-`writePState`, plus the terminal `writePState` row), debug rows 9–10, `failDsbTransaction`, non-timedWait `UserSysOp`, LS64/RCW/MTE-tag
`Mem.Call`, and `profile`/`pac`/`query`/`defect`) is an explicit named field of `PartTakenGaps`,
so the exact remaining gap list is generated by the type.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Footprint transport: `writes.insert (.bInt .SEE)` → `writes ++ [.bInt .SEE]` -/

theorem mem_execWritesFp_of_mem {ws : List Loc} {l : Loc} (h : l ∈ ws) : l ∈ execWritesFp ws :=
  List.mem_insert_of_mem h

theorem see_mem_execWritesFp (ws : List Loc) : Loc.bInt .SEE ∈ execWritesFp ws :=
  List.mem_insert_self

private theorem restore_entry_insert_see (el : BitVec 2) (ws : List Loc)
    (hWd : (execWritesFp ws).Pairwise Exception.Disj) (a b : Regs)
    (h : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ execWritesFp ws))).restore a b = a) :
    (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ (ws ++ [.bInt .SEE])))).restore a b = a := by
  let base : Footprint :=
    [.bBitVec_64 (elrOf el), .bBitVec_64 (spsrOf el), .bBitVec_64 (esrOf el), .bBitVec_64 (Exception.farOf el),
     .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .PFAR_EL1, .bBitVec_64 .PFAR_EL2, .bBitVec_64 .MFAR_EL3,
     .field ._PC, .field .«__BranchTaken», .field .BTypeNext] ++
    ([PField.EXLOCK, .EL, .nRW, .SP, .SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate) ++
    (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)
  have hBaseEq : ∀ extra : Footprint,
      entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ (Iesb.entrySub.spe ++ extra)) =
      base ++ extra := by
    intro extra
    simp [base, entryFootprint, List.append_assoc]
  rw [hBaseEq] at h ⊢
  rw [Exception.restore_append] at h ⊢
  by_cases hSee : Loc.bInt .SEE ∈ ws
  · have hIns : execWritesFp ws = ws := List.insert_of_mem hSee
    rw [hIns] at h
    rw [Exception.restore_append, h]
    exact Exception.restore_self [.bInt .SEE] a
  · have hIns : execWritesFp ws = .bInt .SEE :: ws := List.insert_of_not_mem hSee
    rw [hIns] at h hWd
    have hPerm : (Loc.bInt .SEE :: ws).Perm (ws ++ [.bInt .SEE]) :=
      (List.perm_append_singleton (.bInt .SEE) ws).symm
    rw [← Exception.restore_perm hPerm hWd]
    exact h

/-- Transport `ExceptionOutcomeTaken` from `ws.insert (.bInt .SEE)` to the signed `ws ++ [.bInt .SEE]`. -/
theorem exceptionOutcomeTaken_of_insert_see {ws : List Loc}
    (hWd : (execWritesFp ws).Pairwise Exception.Disj) {cls : ExceptionClass}
    {sX tE : IsaWitness.Std.State} (h : ExceptionOutcomeTaken (execWritesFp ws) cls sX tE) :
    ExceptionOutcomeTaken (ws ++ [.bInt .SEE]) cls sX tE := by
  obtain ⟨el, rec, ret, off, hel, hcls, hEL, ⟨q, d, h1, h2, h3, h4, h5, h6, h7, hmem⟩, hfar⟩ := h
  exact ⟨el, rec, ret, off, hel, hcls, hEL,
    ⟨q, d, h1, h2, h3, h4, h5, h6, restore_entry_insert_see el ws hWd sX.regs tE.regs h7, hmem⟩, hfar⟩

/-- Transport `ExcTakenDone` from `ws.insert (.bInt .SEE)` to the signed `ws ++ [.bInt .SEE]`. -/
theorem excTakenDone_of_insert_see {ws : List Loc}
    (hWd : (execWritesFp ws).Pairwise Exception.Disj) {sX tE : IsaWitness.Std.State}
    (h : ExcTakenDone (execWritesFp ws) sX tE) :
    ExcTakenDone (ws ++ [.bInt .SEE]) sX tE := by
  obtain ⟨cls, hout, hsync⟩ := h
  exact ⟨cls, exceptionOutcomeTaken_of_insert_see hWd hout, hsync⟩

/-! ## `RunOK2` monotonicity and direct barrier discharge -/

/-- Strengthen/weaken the taken-exception postcondition of `RunOK2`. -/
theorem runOK2_mono_exc {α : Type} {Is Iw E1 E2 : IsaWitness.Std.State → Prop}
    (hE : ∀ s, E1 s → E2 s) {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok v t => exact h
  | error err t =>
    cases err with
    | User e =>
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken e
      · simpa [ht] using hE t (by simpa [ht] using h.2)
      · simpa [ht] using h.2
    | _ => exact h

/-- `Call.barrier`: `PreSail.sail_barrier` only logs an event and preserves `regs`/`mem`/`tags`. -/
theorem barrier_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State}
    (h : ExecInvW W sX u) (b : Barrier) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.barrier b).run u) := by
  simp only [Call.run, PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet]
  exact (runOK2_ok () _).2 (execInvW_same (s := u) rfl rfl rfl h)

/-- `Call.barrierExt`: `PreSail.sail_barrier_ext` only logs an event and preserves `regs`/`mem`/`tags`. -/
theorem barrierExt_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State}
    (h : ExecInvW W sX u) (b : Barrier) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.barrierExt b).run u) := by
  simp only [Call.run, PreSail.sail_barrier_ext, PreSail.logEvent, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet]
  exact (runOK2_ok () _).2 (execInvW_same (s := u) rfl rfl rfl h)

/-! ## Census interface (aligned with `ct-1` `S3Census`) -/

/-! ## Call-site premise bundles for every landed call obligation on `main` -/

/-- Transport an `ExceptionOutcomeFrom []` measured from a call state `u` across `ExecInvW W sX u`
to `ExceptionOutcomeTaken W` measured from instruction start `sX`. -/
theorem exceptionOutcomeTaken_of_from_execInvW {W : Footprint} (hW : WriteFpOK W)
    {sX u tE : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {cls : ExceptionClass} (hOut : ExceptionOutcomeFrom [] cls u tE)
    (hEl12 : tE.regs.PSTATE.EL = 1#2 ∨ tE.regs.PSTATE.EL = 2#2) :
    ExceptionOutcomeTaken W cls sX tE := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨_, _, _, _, _, hTI⟩ := execW_iff.1 hEW
  obtain ⟨el, rec, ret, off, _, hcls, hEL, hRec, hFar⟩ := hOut
  have hel : el = 1#2 ∨ el = 2#2 := hEL ▸ hEl12
  obtain ⟨hWd, hWx, hWn⟩ := hW
  obtain ⟨hd, hn⟩ := hWd el hel
  have hRec0 : Iesb.Receipt Iesb.entrySub el rec ret off u tE := by
    simpa only [List.append_nil] using hRec
  exact IsaWitness.Std.Cycle.Proof.S3CensusFpCore.exceptionOutcomeTaken_of_entry_dedup W cls el hel rec ret off sX u tE hcls hEL hFar
    hWx hWn hd hn ha64 hAgree hres (Cycle.takenMem_of_inv hTI) hRec0

/-- 8. `AArch64_SPAlignmentFault`: unconditional `RunOK2` call obligation (`S3SpAlign` lifted across `ExecInvW`). -/
theorem spAlignmentFault_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Exc.spAlignmentFault.run u) := by
  obtain ⟨hEI, _⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, _⟩ := execInv_iff.1 hEI
  obtain ⟨hExec, ⟨hSync, a64enc⟩, kernel, hIT, _, _⟩ := execW_iff.1 hEW
  obtain ⟨tE, hrun, hOut, hEl12, hEdE, hEp⟩ :=
    spAlignmentFault_entry u hExec hSync kernel (thisInstrA64_iff.1 a64enc)
  have hOutCopy := hOut
  obtain ⟨el, rec, ret, off, _, _, hEL, hRec, _⟩ := hOutCopy
  have hel : el = 1#2 ∨ el = 2#2 := hEL ▸ hEl12
  have hRestore : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore
      u.regs tE.regs = u.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    simpa only [List.append_nil] using h6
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
  have hEdFinal : EdscrOk t := by
    unfold EdscrOk at hEdE ⊢
    rw [hEdT]; exact hEdE
  rw [hrun]
  exact runOK2_taken ⟨.alignment, exceptionOutcomeTaken_of_from_execInvW hW ha64 hI hOut hEl12,
    t, hSyncEnd, hEdFinal⟩

private theorem undefSyndrome_keeps (s : IsaWitness.Std.State) :
    ∃ record : ExceptionRecord, Drive.Keeps (ExceptionSyndrome .Exception_Uncategorized) s record ∧
      record.exceptype = .Exception_Uncategorized ∧ record.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem undef_handoff_pavalid (s : IsaWitness.Std.State)
    (h0 : s.regs.PSTATE.EL = EL0) :
    ∃ (before : IsaWitness.Std.State) (rec : ExceptionRecord),
      Drive.Same s before ∧
      rec.exceptype = .Exception_Uncategorized ∧
      rec.pavalid = false ∧
      AArch64_UndefinedFault () s =
        AArch64_TakeException (undefTarget (Regime.el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27))
          rec s.regs._PC 0 before := by
  let u := (Regime.el2Enabled s).2
  have hEL2 : EL2Enabled () s = .ok (Regime.el2Enabled s).1 u := Regime.el2Enabled_run s
  have hFrame := Translate.Proof.el2Enabled_frame s
  have hSameU : Drive.Same s u := ⟨hFrame.1, hFrame.2.1, hFrame.2.2.2.2.2.2, hFrame.2.2.1⟩
  have hpc := IsaWitness.Std.thisInstrAddr_run u
  rw [hSameU.1] at hpc
  obtain ⟨rec0, ⟨u2, hSyn, k1, k2, k3, k4⟩, hTy0, hPa0⟩ := undefSyndrome_keeps u
  have hSameU2 : Drive.Same s u2 := ⟨k1.trans hSameU.1, k2.trans hSameU.2.1,
    k3.trans hSameU.2.2.1, k4.trans hSameU.2.2.2⟩
  refine ⟨u2, rec0, hSameU2, hTy0, hPa0, ?_⟩
  unfold AArch64_UndefinedFault
  have rP : ∀ t : IsaWitness.Std.State, (PreSail.readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t :=
    fun _ => rfl
  have rH : ∀ t : IsaWitness.Std.State, (PreSail.readReg Register.HCR_EL2 : SailM (BitVec 64)) t =
      .ok (Register.HCR_EL2.get t.regs) t := fun _ => rfl
  have hel : u2.regs.PSTATE.EL = EL0 := by rw [hSameU2.1]; exact h0
  have hcr : (Register.HCR_EL2.get u.regs).getLsbD 27 = (Register.HCR_EL2.get s.regs).getLsbD 27 := by
    rw [hSameU.1]
  simp only [bind, EStateM.bind, rP, pure, EStateM.pure, h0, beq_self_eq_true, ite_true]
  cases hE2 : (Regime.el2Enabled s).1 <;>
  · simp only [hEL2, hE2, EStateM.bind, EStateM.pure, rH, hcr_tge_beq, hcr, ite_true, ite_false,
      Bool.false_eq_true, hpc, hSyn, hel]
    cases (Register.HCR_EL2.get s.regs).getLsbD 27 <;> simp [EL0, EL1, undefTarget_eq]

/-- 9. `AArch64_UndefinedFault`: unconditional `RunOK2` call obligation (`UndefEntry` + `taken_of_handoff_edscr`). -/
theorem undefinedFault_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Exc.undefinedFault.run u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  obtain ⟨step, _⟩ := (cycleExecReady_iff u).1 hEW.1
  obtain ⟨before, rec, hSame, hTy, hNoPa, hRunEq⟩ :=
    undef_handoff_pavalid u step.user.el0
  let target := undefTarget (Regime.el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27)
  have hLevels : target = 1#2 ∨ target = 2#2 := by
    unfold target undefTarget
    cases (Regime.el2Enabled u).1 <;> cases (Register.HCR_EL2.get u.regs).getLsbD 27 <;> simp [EL1, EL2]
  have hEl2 : target = 2#2 → (Regime.el2Enabled u).1 = true := fun h2 => undefTarget_el2 _ _ h2
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hTy]; exact (entryLivenessKind_iff _).2 (by simp)
  have hNoWritesFar : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hTy]; decide
  have hNoFar : Exception.reportsFar rec.exceptype = false := by
    rw [hTy]; decide
  obtain ⟨tE, hTake, hEp, hRec, _, hEdscr⟩ :=
    taken_of_handoff_edscr u before target rec u.regs._PC 0 hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hI)
      hSame hLevels hEl2 hKindL hNoPa hNoWritesFar
  show RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_UndefinedFault () u)
  rw [hRunEq, hTake]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 hI hLevels hEp hNoFar hRec hEdscr)

/-- 10. `Exc.alignmentAbort`: `RunOK2` call obligation (`S3AlignAbort` lifted across `ExecInvW`). -/
theorem alignmentAbort_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (va : BitVec 64) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Exc.alignmentAbort va acc).run u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  obtain ⟨tE, hrun⟩ :=
    alignmentAbort_live u hEW.1 hEW.2.1.1 (thisInstrA64_iff.1 hEW.2.1.2) va acc noLs64 data
  obtain ⟨hOut, hEl12, hSync⟩ :=
    alignmentAbort_entry u hEW.1 hEW.2.1.1 hEW.2.2.1 hEW.2.2.2.1 va acc noLs64 data tE hrun
  rw [hrun]
  exact runOK2_taken ⟨.dataAbort, exceptionOutcomeTaken_of_from_execInvW hW ha64 hI hOut hEl12, hSync⟩

theorem el3RouteTrap_systemAccessTrap {u : IsaWitness.Std.State} {el : BitVec 2} {ec : Int} :
    EL3RouteTrap u (.systemAccessTrap el ec) ↔ el = 3#2 ∧ ec = 7 ∧ SysTable.fpTrap3 u.regs = true := Iff.rfl

theorem el3RouteTrap_takeException {u : IsaWitness.Std.State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} :
    EL3RouteTrap u (.takeException el rec ret off) ↔
      el = 3#2 ∧ (EL3WfxTrap u.regs rec ∨ EL3PacTrap u.regs rec) ∧ EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧ (ExceptionClass.ofException rec.exceptype).writesFar = false :=
  Iff.rfl

/-- Negative control: an EL1 system access trap is not an EL3 route trap. -/
theorem not_el3RouteTrap_el1 {u : IsaWitness.Std.State} {ec : Int} : ¬ EL3RouteTrap u (.systemAccessTrap 1#2 ec) :=
  fun h => absurd h.1 (by decide)

/-- A register file with EL3 implemented and the given `CPTR_EL3` / `SCR_EL3`. -/
private noncomputable def el3RegsR (cptr scr : BitVec 64) : Regs :=
  Register.FeatureImpl.set ((default : Regs).FeatureImpl.set (num_of_Feature .FEAT_AA64EL3).toNat true (by decide))
    (Register.SCR_EL3.set scr (Register.CPTR_EL3.set cptr default))

/-- Non-vacuity (FP branch): EL3 implemented, `CPTR_EL3.TFP = 1`. -/
theorem el3RouteTrap_fp_sat : ∃ u : IsaWitness.Std.State, EL3RouteTrap u (.systemAccessTrap 3#2 7) :=
  ⟨{ (default : IsaWitness.Std.State) with regs := el3RegsR 0x400#64 0#64 }, rfl, rfl, by decide⟩

/-- Non-vacuity (WFx branch): EL3 implemented, `SCR_EL3.TWE = 1`, a WFx trap record. -/
theorem el3RouteTrap_wfx_sat : ∃ (u : IsaWitness.Std.State) (rec : ExceptionRecord),
    EL3RouteTrap u (.takeException 3#2 rec 0#64 0) :=
  ⟨{ (default : IsaWitness.Std.State) with regs := el3RegsR 0#64 0x2000#64 },
    { (default : ExceptionRecord) with exceptype := .Exception_WFxTrap },
    rfl, Or.inl ⟨rfl, by decide, Or.inl (by decide)⟩,
    Or.inl ((entryLivenessKind_iff _).2 (Or.inl (by simp))), rfl, by decide, by decide⟩

/-- Non-vacuity (PAC branch, decision 128): EL3 implemented, `SCR_EL3.API = 0`, a PAC trap record. -/
theorem el3RouteTrap_pac_sat : ∃ (u : IsaWitness.Std.State) (rec : ExceptionRecord),
    EL3RouteTrap u (.takeException 3#2 rec 0#64 0) :=
  ⟨{ (default : IsaWitness.Std.State) with regs := el3RegsR 0#64 0#64 },
    { (default : ExceptionRecord) with exceptype := .Exception_PACTrap },
    rfl, Or.inr ⟨rfl, by decide, by decide⟩,
    Or.inl ((entryLivenessKind_iff _).2 (Or.inl (by simp))), rfl, by decide, by decide⟩

/-- Negative control: with `SCR_EL3.TWE = TWI = 0` the WFx record is not an EL3 route trap. -/
theorem not_el3RouteTrap_wfx_clear : ∃ (u : IsaWitness.Std.State) (rec : ExceptionRecord),
    SimdAccess.hasEL3 u.regs = true ∧ rec.exceptype = .Exception_WFxTrap ∧
      ¬ EL3RouteTrap u (.takeException 3#2 rec 0#64 0) :=
  ⟨{ (default : IsaWitness.Std.State) with regs := el3RegsR 0#64 0#64 },
    { (default : ExceptionRecord) with exceptype := .Exception_WFxTrap }, by decide, rfl,
    fun h => by
      rcases h.2.1 with ⟨_, _, h' | h'⟩ | ⟨hk, _⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd hk (by simp)⟩

/-- Under the invariant (`noAArch32Above`, `FEAT_AA64EL0`), the model's `EL2Enabled` is the pure `el2At` the programs
test (ct-1 f6f3: path guards record `el2At`, never the state computation). -/
theorem el2Enabled_fst_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) :
    (Regime.el2Enabled u).1 = SimdAccess.el2At u.regs := by
  have hU := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
  rw [SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0]

/-- Master dispatcher for all 10 `Exc` constructors, wiring all 7 `S3ExcCallsRunOK` lemmas plus
`spAlignmentFault_runOK2`, `undefinedFault_runOK2`, and `alignmentAbort_runOK2`. -/
theorem exc_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (e : Exc)
    (hP : ExcCallPremise u e) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u) := by
  cases e with
  | callSupervisor imm =>
    exact callSupervisor_runOK2 hW ha64 hI imm
  | softwareBreakpoint imm =>
    exact softwareBreakpoint_runOK2 hW ha64 hI imm
  | branchTargetException va =>
    exact branchTargetException_runOK2 hW ha64 hI va
  | checkSupervisorTrap imm =>
    exact checkSupervisorTrap_runOK2 hW ha64 hI imm
  | spAlignmentFault =>
    exact spAlignmentFault_runOK2 hW ha64 hI
  | undefinedFault =>
    exact undefinedFault_runOK2 hW ha64 hI
  | alignmentAbort va acc =>
    exact alignmentAbort_runOK2 hW ha64 hI va acc hP.1 hP.2
  | fpAccessTrap el =>
    simp only [ExcCallPremise, ← el2Enabled_fst_of_execInvW hI] at hP
    exact fpAccessTrap_runOK2 hW ha64 hI el hP
  | systemAccessTrap el ec =>
    simp only [ExcCallPremise, ← el2Enabled_fst_of_execInvW hI] at hP
    exact systemAccessTrap_runOK2 hW ha64 hI el ec hP.1 hP.2
  | takeException el rec ret off =>
    simp only [ExcCallPremise, ← el2Enabled_fst_of_execInvW hI] at hP
    exact takeException_ext_runOK2 hW ha64 hI el rec ret off hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2

/-- `memRead_runOK2_of_premise` before weakening the terminal to `ExcTakenDone`. -/
private theorem memRead_runOK2_of_premise_rd {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hP : MemReadPremise u va n acc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  rcases hP with
    ⟨c, hScope, hNoH, hWth, hData, hNoOrd, hQ, hMem, hLit, hBack⟩ |
    ⟨c, hScope, hScopes, hNoH, hData, hMem, hNoOrd, hWth, hMis, hCross, hBack⟩ |
    ⟨c, hScope, hNH, hData, hOrd, hWth, hMem, hLit, hWhole, hLanes, hBytes⟩ |
    ⟨c, hEx⟩ | ⟨rfl, c, hSimd⟩ | ⟨rfl, c, hMid⟩ |
    ⟨c, hScope, hFault, hNH, hData, hMem, hWth, hCross⟩
  · exact memRead_runOK2NT hW ha64 hI hScope hNoH hWth hData hNoOrd hQ hMem hLit hBack
  · exact memRead_byteCross_runOK2V hW ha64 hI hScope hScopes hNoH hData hMem hNoOrd hWth hMis hCross hBack
  · exact memRead_orderedData_runOK2V hW ha64 hI hScope hNH hData hOrd hWth hMem hLit hWhole hLanes hBytes
  · have hO := exclReadObligationNT; unfold ExclReadObligationNT at hO
    exact hO W sX u va n acc c ⟨hW, ha64, hI, hEx⟩
  · have hO := simdHalvesReadObligationNT; unfold SimdHalvesReadObligationNT at hO
    exact hO W sX u va acc c ⟨hW, ha64, hI, hSimd⟩
  · -- decision 113 b1 (surge-stageb 2fc8679): the ordered 16-byte AdvSIMD read at 8 mod 16
    exact memReadSimdMid_runOK2_of_args hW ha64 hI hMid
  · -- plan item 3.6: a straddling access, its first byte's walk only faulting
    exact S3StraddleCall.memRead_straddle_runOK2 hW ha64 hI hScope hFault hNH hData hMem hWth hCross

theorem memRead_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hP : MemReadPremise u va n acc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read va n acc u) :=
  runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone) (memRead_runOK2_of_premise_rd hW ha64 hI hP)

theorem memReadP_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hP : MemReadPPremise u va n acc pair) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read__1 va n acc pair u) := by
  refine runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone) ?_
  rcases hP with
    ⟨c, hScope, hNoH, hWth, hPWth, hData, hNoOrd, hQ, hMem, hLit, hBack⟩ |
    ⟨c, hScope, hScopes, hNoH, hData, hMem, hNoOrd, hWth, hMis, hCross, hBack⟩ |
    ⟨rfl, c, hSimd⟩ |
    ⟨rfl, c, hPairCross⟩ |
    ⟨c, hScope, hFault, hNoH, hData, hMem, hNoOrd, hWth, hMis, hCross⟩ |
    ⟨rfl, hSW, hSingle⟩ |
    ⟨rfl, c, hScope, hNH, hData, hOrd, hWth, hMem, hLit, hMis, hWhole, hLanes, hBytes⟩ |
    ⟨rfl, c, hScope, hFault, hNH, hData, hMem, hOrd, hWth, hMis, hCross⟩
  · exact memReadP_runOK2NT hW ha64 hI pair hScope hNoH hWth hPWth hData hNoOrd hQ hMem hLit hBack
  · exact memReadP_byteCross_runOK2V hW ha64 hI hScope hScopes hNoH hData hMem hNoOrd hWth pair hMis hCross hBack
  · have hO := simdHalvesReadPObligationNT; unfold SimdHalvesReadPObligationNT at hO
    exact hO W sX u va acc c pair ⟨hW, ha64, hI, hSimd⟩
  · -- decision 113 P4a/P4b (surge-stageb 989a2f6): pair read at a half-aligned address crossing a 16-byte quantity
    exact memReadPPairCross_runOK2_of_args hW ha64 hI hPairCross
  · -- plan item 3.6: a straddling access, its first byte's walk only faulting
    exact S3StraddleCall.memReadP_straddle_runOK2 hW ha64 hI hScope hFault hNoH hData hMem hNoOrd hWth hMis hCross
  · -- plan item 3.7 (decision 224): a single `.readP` is `Mem_read`
    rw [memRead1_false_eq va acc hSW]
    exact memRead_runOK2_of_premise_rd hW ha64 hI hSingle
  · -- plan item 3.7 (decision 224): an ordered pair read outside the AdvSIMD halves
    exact memReadP_orderedData_runOK2V hW ha64 hI true hScope hNH hData hOrd hWth hMem hLit hMis hWhole hLanes hBytes
  · -- plan items 3.6 / 3.7: an ordered straddling pair read, its first byte's walk only faulting
    exact memReadP_ordered_lane0_runOK2 hW ha64 hI true hScope hFault hNH hData hOrd hWth hMem hMis hCross

theorem memWrite_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hP : MemWritePremise u va n acc v) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u) := by
  refine runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone) ?_
  rcases hP with
    ⟨c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩ |
    ⟨c, hSc, hD, hNH, hEx, hAt, hRcw, hWr, hM, hWth, hOrd, hL, hLn, hWh, hBy⟩ |
    ⟨c, hSc, hG, hEx, hRcw, hWr, hM, hL, hWth, hBk⟩ |
    ⟨c, hSc, hScs, hSt, hM, hNH, hWth, hMis, hCr, hL, hRam⟩ |
    ⟨rfl, c, hSc, hSt, hM, hAl, hAs, hL, hF, hS⟩ |
    ⟨c, hSc, hFault, hTy, hNH, hEx, hAt, hRcw, hWr, hRd, hM, hWth, hL, hCr⟩
  · exact memSet_runOK2 hW ha64 hB hI hSc hSt hM hNH hWth hQ hL v hRam hT
  · exact memSetOrderedData_runOK2V hW ha64 hB hI hSc hD hNH hEx hAt hRcw hWr hM v hWth hOrd hL hLn hWh hBy
  · exact exclusiveMemStore_runOK2 hW ha64 hB hI hSc hG hEx hRcw hWr hM v hL hWth hBk
  · exact memSet_byteCross_runOK2V hW ha64 hB hI hSc hScs hSt hM hNH v hWth hMis hCr hL hRam
  · unfold Mem_set
    exact memSet2SimdHalves_runOK2 hW ha64 hB hI hSc hSt hM false hAl hAs hL _ hF hS
  · -- plan item 3.6: a straddling access, its first byte's walk only faulting
    exact S3StraddleCall.memWrite_straddle_runOK2 hW ha64 hI hSc hFault hTy hNH hEx hAt hRcw hWr hRd hM hWth hL hCr v

theorem memWriteP_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} {v : BitVec (n * 8)}
    (hP : MemWritePPremise u va n acc pair v) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__1 va n acc pair v u) := by
  refine runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone) ?_
  rcases hP with
    ⟨rfl, c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩ |
    ⟨rfl, c, hSc, hSt, hG, hM, hWth, hQ, hL, hRam, hT⟩ |
    ⟨rfl, c, hSc, hG, hEx, hRcw, hWr, hM, hL, hWth, hBk⟩ |
    ⟨rfl, c, hSc, hSt, hG, hM, hWth, hAl, hCr, hL, hF, hS⟩ |
    ⟨rfl, c, hSc, hScs, hSt, hM, hNH, hWth, hMis, hCr, hL, hRam⟩ |
    ⟨rfl, c, hSc, hFault, hSt, hM, hNH, hWth, hMis, hCr, hL⟩
  · exact memSet1_runOK2 hW ha64 hB hI hSc hSt hM hNH hWth hQ hL v hRam hT
  · exact memSet1Pair_runOK2 hW ha64 hB hI hSc hSt hG hM hWth hQ hL v hRam hT
  · exact exclusiveMemStore_runOK2 hW ha64 hB hI hSc hG hEx hRcw hWr hM v hL hWth hBk
  · unfold Mem_set__1
    exact memSet2PairCross_runOK2 hW ha64 hB hI hSc hSt hG hM hWth hAl hCr hL _ hF hS
  · unfold Mem_set__1
    exact memSet2DataByteCross_runOK2V hW ha64 hB hI hSc hScs hSt hM hNH _ hWth true hMis hCr hL hRam
  · -- plan item 3.6: a straddling access, its first byte's walk only faulting
    exact S3StraddleCall.memWriteP_straddle_runOK2 hW ha64 hI hSc hFault hSt hM hNH hWth hMis hCr hL v

theorem memWritePO_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool} {v : BitVec (n * 8)}
    (hP : MemWritePOPremise u va n acc pair hi v) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set__2 va n acc pair hi v u) := by
  refine runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone) ?_
  rcases hP with
    ⟨rfl, rfl, c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩ |
    ⟨rfl, rfl, c, hSc, hSt, hG, hM, hWth, hQ, hL, hRam, hT⟩ |
    ⟨rfl, rfl, c, hSc, hSt, hG, hM, hWth, hAl, hCr, hL, hF, hS⟩ |
    ⟨rfl, c, hSc, hScs, hSt, hM, hNH, hWth, hMis, hCr, hL, hRam⟩ |
    ⟨rfl, rfl, c, hSc, hSt, hM, hAl, hAs, hL, hF, hS⟩
  · exact memSet2_runOK2 hW ha64 hB hI hSc hSt hM hNH hWth hQ hL v hRam hT
  · exact memSet2Pair_runOK2 hW ha64 hB hI hSc hSt hG hM hWth hQ hL v hRam hT
  · exact memSet2PairCross_runOK2 hW ha64 hB hI hSc hSt hG hM hWth hAl hCr hL v hF hS
  · exact memSet2DataByteCross_runOK2V hW ha64 hB hI hSc hScs hSt hM hNH v hWth pair hMis hCr hL hRam
  · exact memSet2SimdHalves_runOK2 hW ha64 hB hI hSc hSt hM pair hAl hAs hL (v : BitVec 128) hF hS

/-- The atomic clause's state-relative fields (census: `accAtomicOpProg` peeks them at the call state's registers)
become the fixed EL0 / non-secure / non-transactional facts under `ExecInvW` (boss 97ac item 1). -/
theorem atomicAcc_fixed_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    {acc : AccessDescriptor} (hEl : acc.el = u.regs.PSTATE.EL) (hSs : acc.ss = Mem.security0 u.regs)
    (hTx : acc.transactional = Mem.tmeFlag u.regs) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ acc.transactional = false := by
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  refine ⟨hEl.trans hStep.user.el0, hSs.trans ?_, hTx.trans ?_⟩
  · unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  · unfold Mem.tmeFlag
    rw [hNoTme]; rfl

/-- A data access's level, security state and TME flag under the invariant (decision 157): each is the call state's
or the fixed EL0 one (`PartTakenQ`'s `.read`/`.readP`/`.write`/`.writeP` clauses), so it is EL0, non-secure,
non-transactional. -/
theorem accFixed_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    {acc : AccessDescriptor} (hEl : acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0)
    (hSs : acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure)
    (hTx : acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ acc.transactional = false := by
  have hStep := hI.1.1.1.1
  have hNonSec := hI.1.1.1.2
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hS0 : Mem.security0 u.regs = SecurityState.SS_NonSecure := by
    unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hT0 : Mem.tmeFlag u.regs = false := by
    unfold Mem.tmeFlag
    rw [hNoTme]; rfl
  exact ⟨hEl.elim (·.trans hStep.user.el0) id, hSs.elim (·.trans hS0) id, hTx.elim (·.trans hT0) id⟩

/-- `PartTakenQ`'s atomic clause at a call state in the invariant, in the fixed form (as before boss 97ac item 1). -/
theorem partTakenQ_atomic_fixed {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    {k : Nat} {va : BitVec 64} {cmp op : BitVec k} {acc : AccessDescriptor}
    (hQ : PartTakenQ u (.mem (.atomic va cmp op acc))) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
    acc.acctype = AccessType.AccessType_GPR ∧
    acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.atomicop = true ∧ acc.rcw = false := by
  obtain ⟨hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hAt, hRcw, -⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := atomicAcc_fixed_of_execInvW hI hEl hSs hTx
  exact ⟨hEl0, hNs, hTy, hTx0, hNf, hFf, hLs, hTa, hA32, hAt, hRcw⟩

theorem memAtomic_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    {k : Nat} {va : BitVec 64} {cmp op : BitVec k} {acc : AccessDescriptor}
    (hP : MemAtomicPremise u va cmp op acc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (MemAtomic va cmp op acc u) := by
  obtain ⟨n, rfl, c, hSc, hAt, hM, hNoSO, hLE, hSz, hCh, hTags⟩ := hP
  exact runOK2_mono_exc (fun _ => excTakenDone_of_readAbortDone)
    (memAtomic_runOK2 hW ha64 hB hI cmp op hSc hAt hM hNoSO hLE hSz hCh hTags)

/-- A form calling `setExclusive` has the exclusive monitor in its call footprint. -/
theorem monitor_mem_callWrites {cs : List CallKind} (h : CallKind.setExclusive ∈ cs) :
    Loc.bBool .__ExclusiveMonitorSet ∈ callWrites cs := by
  unfold callWrites
  have : Loc.bBool .__ExclusiveMonitorSet ∈ cs.flatMap callKindWrites :=
    List.mem_flatMap.2 ⟨_, h, by simp [callKindWrites]⟩
  simpa [List.mem_eraseDups] using this

/-- A form with a `profile` call writes the cycle-ambient profiling state (decision 112). -/
theorem profile_mem_callWrites {cs : List CallKind} (h : CallKind.profile ∈ cs) {l : Loc} (hl : l ∈ CycleAmbient.tail) :
    l ∈ callWrites cs := by
  unfold callWrites
  have : l ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by simpa [callKindWrites] using hl⟩
  simpa [List.mem_eraseDups] using this

/-- A form with a `pac` call writes `RC` (`callKindWrites .pac = [.field .RC]`). -/
theorem rc_mem_callWrites {cs : List CallKind} (h : CallKind.pac ∈ cs) : Loc.field .RC ∈ callWrites cs := by
  unfold callWrites
  have : Loc.field .RC ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by simp [callKindWrites]⟩
  simpa [List.mem_eraseDups] using this

theorem callTaken_of_done {W : Footprint} {sX t : IsaWitness.Std.State} (h : ExcTakenDone W sX t) :
    CallTaken W sX t := .inl h

theorem callTaken_of_timedWaitTaken {W : Footprint} {sX t : IsaWitness.Std.State} (h : TimedWaitTaken W sX t) :
    CallTaken W sX t :=
  h.elim (fun hI => .inr ⟨hI, ((cycleExecReady_iff t).1 hI.1.1.1).1.user.el0⟩) .inl

/-- `RunOK2` is monotone in the taken-exception end. -/
theorem runOK2_weaken_taken {α : Type} {Is Iw : IsaWitness.Std.State → Prop}
    {E1 E2 : IsaWitness.Std.State → Prop} {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok a s => exact h
  | error e s =>
    cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact hE s h.2
      · simp only [ht] at h ⊢; exact h.2
    | _ => exact h

theorem timedWait_runOK2_of_premise {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (tw : TimedWait) (hP : TimedWaitPremise W sX u tw) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u) := by
  obtain ⟨hWait, hNoEl3⟩ := hP
  refine runOK2_weaken_taken (fun _ => callTaken_of_timedWaitTaken) ?_
  cases tw with
  | event timeout => exact hintWfeTimed_runOK2 hW hWd hWait ha64 hI hNoEl3 timeout.toNat
  | interrupt timeout => exact hintWfiTimed_runOK2 hW hWd hWait ha64 hI hNoEl3 timeout.toNat

/-! ## Master call dispatcher and `PartTaken` theorem with explicit named gap hypotheses -/

/-- Master `RunOK2` dispatcher over all constructors of `Call`, `Exc`, `Mem.Call`, and `UserSysOp`,
wiring every landed call obligation on `main` directly, with the remaining open call obligations
listed as explicit named hypotheses. -/
theorem call_runOK2_of_gaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    {calls : List CallKind} {α : Type} (c : Call α) (hk : c.kind ∈ calls) (hI : ExecInvW W sX u) (hQ : Q u c)
    (hNT : ¬ PartTakenTerm c)
    (excArgs : ∀ (e : Exc), Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    (el3Traps : ∀ (e : Exc), EL3TrapCallR u e →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    (memReadArgs :
      (∀ va n acc, Q u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    (memStoreArgs :
      (∀ va n acc v, Q u (.mem (.write va n acc v)) → MemWritePremise u va n acc v) ∧
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    (memAtomicArgs : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      Q u (.mem (.atomic va cmp op acc)) → MemAtomicPremise u va cmp op acc)
    (memExclusiveArgs : ∀ (va : BitVec 64) (size : Int),
      (CallKind.setExclusive ∈ calls → Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise W u va size) ∧
      (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    (memGcsGuard :
      (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    (memOpenKinds :
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, Q u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, CallKind.load64B ∈ calls → Q u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, CallKind.store64B ∈ calls → Q u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, CallKind.store64BRet ∈ calls → Q u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    (timedWaitCalls : ∀ (tw : TimedWait), CallKind.timedWait ∈ calls → Q u (.userSys (.timedWait tw)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u))
    (sysCalls : ∀ (op : SysOp), ¬ PartTakenTerm (Call.sys op) → Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    (userSysOtherCalls : ∀ (op : UserSysOp), (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      Q u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    (debugCalls : ∀ (op : DebugOp), Q u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    (failDsbTransaction : Q u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    (otherCalls :
      (∀ op, CallKind.profile ∈ calls → Q u (.profile op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, CallKind.pac ∈ calls → Q u (.pac op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {β : Type} (q : RegQuery β), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, Q u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u) := by
  cases c with
  | barrier b =>
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| barrier_runOK2 hI b
  | barrierExt b =>
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| barrierExt_runOK2 hI b
  | exc e =>
    exact (excArgs e hQ).elim (fun h => runOK2_weaken_taken (fun _ => callTaken_of_done) <| exc_runOK2_of_premise hW ha64 hI e h)
      (fun h => runOK2_weaken_taken (fun _ => callTaken_of_done) <| el3Traps e h)
  | mem mc =>
    cases mc with
    | read va n acc =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memRead_runOK2_of_premise hW ha64 hI (memReadArgs.1 va n acc hQ)
    | readP va n acc pair =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memReadP_runOK2_of_premise hW ha64 hI (memReadArgs.2 va n acc pair hQ)
    | write va n acc v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memWrite_runOK2_of_premise hW ha64 hB hI (memStoreArgs.1 va n acc v hQ)
    | writeP va n acc pair v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memWriteP_runOK2_of_premise hW ha64 hB hI (memStoreArgs.2.1 va n acc pair v hQ)
    | writePO va n acc pair hi v =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memWritePO_runOK2_of_premise hW ha64 hB hI (memStoreArgs.2.2 va n acc pair hi v hQ)
    | atomic va cmp op acc =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| memAtomic_runOK2_of_premise hW ha64 hB hI (memAtomicArgs va cmp op acc hQ)
    | setExclusive va size =>
      obtain ⟨hMon, n, c, rfl, hBound, hSc, hMem, hSec⟩ := (memExclusiveArgs va size).1 hk hQ
      exact runOK2_mono_exc (fun _ h => callTaken_of_done (excTakenDone_of_readAbortDone h))
        (setExclusive_runOK2 hW hWd hMon ha64 hI hSc hMem hSec hBound)
    | exclusivePass va size =>
      obtain ⟨n, c, rfl, hBound, hSc, hMem, hSec⟩ := (memExclusiveArgs va size).2 hQ
      exact runOK2_mono_exc (fun _ h => callTaken_of_done (excTakenDone_of_readAbortDone h))
        (exclusivePass_runOK2 hW ha64 hI hSc hMem hSec hBound)
    | gcsPush v =>
      have hTrue := memGcsGuard.1 v hQ
      have hFalse := gcsPushAt_false_of_execInvW hI
      exact absurd (hFalse.symm.trans hTrue) (by decide)
    | gcsPop v kind =>
      have hTrue := memGcsGuard.2 v kind hQ
      have hFalse := gcsPushAt_false_of_execInvW hI
      exact absurd (hFalse.symm.trans hTrue) (by decide)
    | atomicRCW va cmp op acc =>
      exact memOpenKinds.1 va cmp op acc hQ
    | tagRead va acc =>
      exact memOpenKinds.2.1 va acc hQ
    | tagWrite va acc tag =>
      exact memOpenKinds.2.2.1 va acc tag hQ
    | load64B va acc =>
      exact memOpenKinds.2.2.2.1 va acc hk hQ
    | store64B va v acc =>
      exact memOpenKinds.2.2.2.2.1 va v acc hk hQ
    | store64BRet va v acc =>
      exact memOpenKinds.2.2.2.2.2 va v acc hk hQ
  | userSys op =>
    cases op with
    | timedWait tw =>
      exact timedWaitCalls tw hk hQ
    | read r t =>
      exact absurd trivial hNT
    | write r t =>
      exact absurd trivial hNT
    | keyed row t =>
      exact absurd trivial hNT
    | dcZva t =>
      exact userSysOtherCalls (.dcZva t) (fun _ h => by cases h) hNT hQ
    | msrImm op1 crm op2 field operand =>
      exact absurd trivial hNT
    | hint op =>
      exact absurd trivial hNT
  | sys op =>
    exact sysCalls op hNT hQ
  | debug op =>
    exact debugCalls op hQ
  | failDsbTransaction =>
    exact failDsbTransaction hQ
  | profile op =>
    exact otherCalls.1 op hk hQ
  | pac op =>
    exact otherCalls.2.1 op hk hQ
  | query q =>
    exact runOK2_weaken_taken (fun _ => callTaken_of_done) <| query_runOK2 hI q (otherCalls.2.2.1 q hQ (bigEndPre_of_execInvW hI))
  | defect d =>
    exact otherCalls.2.2.2 d hQ

/-- Terminal-call dispatcher (Gaps 11T, 12T): a `PartTakenTerm` call is `Call.sys (.writePState ..)` or a user
system-register call, whose normal results need only the weak invariant `ExecW sX` (`prog_runOK_execInvTS`'s
`hCallT`). -/
theorem callT_runOK2_of_gaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {W : Footprint} {sX u : IsaWitness.Std.State} {α : Type} (c : Call α) (hQ : Q u c) (hT : PartTakenTerm c)
    (sysCallsT : ∀ (field : PSTATEField) (operand : BitVec 4), Q u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    (sysRegCallsT : ∀ (op : SysOp), PartTakenTerm (Call.sys op) → (∀ f o, op ≠ .writePState f o) →
      Q u (.sys op) → RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    (userSysCallsT : ∀ (op : UserSysOp), PartTakenTerm (Call.userSys op) → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u) := by
  cases c with
  | userSys op => exact userSysCallsT op hT hQ
  | sys op =>
    cases op with
    | writePState field operand => exact sysCallsT field operand hQ
    | _ => exact sysRegCallsT _ hT (fun _ _ h => by cases h) hQ
  | _ => exact absurd hT (by simp [PartTakenTerm])

/-- **S3 Part (d) (`PartTaken`) with the remaining open pieces as explicit named hypotheses**
(so the exact gap list is generated by the type). Chains `reachExecInv`, `census`,
`S3ExecInv.prog_runOK_execInv`, `call_runOK2_of_gaps`, `raiseOK2_untaken`, and
`excTakenDone_of_insert_see`. -/
theorem s3_partTaken_of_gaps {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv` premise)**.
    (drawsSafe : ∀ (inv : InventoryWitnesses) (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      classify inv w = some d0 → c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨ `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, Q u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, Q u (.mem (.write va n acc v)) → MemWritePremise u va n acc v) ∧
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      DataMemoryBacked sX → ExecInvW W sX u → Q u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈ W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int),
      W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → Q u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
      (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` + census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, Q u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → Q u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA = false →
        Q u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    -- **Gap 10 (`UserSysOp.timedWait` — EL3 `SCR_EL3.TWE`/`TWI = 0#1`, `waitStateLocs ⊆ W`, and EL0 `EndOfInstruction ()`)**.
    (timedWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (tw : TimedWait),
      ExecInvW W sX u → Q u (.userSys (.timedWait tw)) → TimedWaitPremise W sX u tw)
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`, `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → Q u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → Q u (.sys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 10b (plain `WFE` / `WFI` hint wait premise, `HintWaitPremise`)**.
    (hintWaitArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SystemHintOp),
      ExecInvW W sX u → Q u (.userSys (.hint op)) → HintWaitPremise W op)
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration (`S3Hyp.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → (∀ h, op = .hint h → HintWaitPremise W h) →
      EL3TrapsAt W sX → ExecInvW W sX u → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      Q u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u → Q u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      (∀ op, Q u (.profile op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, Q u (.pac op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, Q u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    PartTakenDecl := by
  intro real _ _ inv s c acc H sF sX sExec drawn w d cs hReach hExecF tE hRun hNeEl0
  obtain ⟨hcs, _, hExecArm⟩ := hExecF
  have hInv : inv d.form = some d.witness := d.inInv
  obtain ⟨hWritesSub, hWriteFpOK, hWriteDisj, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩ :=
    census inv s c acc H d.form d.witness hInv
  obtain ⟨hExec, hBacked, ha64, hFIX⟩ := reachExec_execInv H hReach
  -- (e1) readiness at decode (`s3_partReadyExec`) gives the memory configuration at `sX`.
  have hMemX : Mem.Store.MemPremises sX := hExecArm.elim
    (fun h => (s3_partReadyExec inv s c acc H sF sX drawn w d hReach h.1).2.2.2)
    (fun ⟨d0, _, _, hcl, _⟩ => (s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl).2.2.2)
  have hFeatS : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hFIX]
  have hIntU : ∀ {W : Footprint} {u : IsaWitness.Std.State}, ExecInvW W sX u →
      UserView.CycleInterruptEntryConfig u.regs := fun hI =>
    ⟨hI.1.1.2.1.1.1, ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.1, hI.1.1.2.1.1.2.1,
      ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.2.2⟩
  have hEL3 : ∀ {W : Footprint}, WriteFpOK W → W.Pairwise Exception.Disj → EL3TrapsAt W sX :=
    fun hW hWd _ e hIt h => el3Traps e hW hWd ha64 hIt h
  have hLs64Off : d.form ∈ ls64Forms → featureAt sX.regs .FEAT_LS64 = false := by
    intro hMem
    cases hF : featureAt sX.regs .FEAT_LS64 with
    | false => rfl
    | true =>
      have hFs : featureAt s.regs .FEAT_LS64 = true := by
        simpa only [featureAt, hFIX] using hF
      have hNone := H.ls64Out hFs d.form hMem
      rw [hInv] at hNone
      cases hNone
  let W' : Footprint := execWritesFp (d.witness.effects.writes ++ callWrites d.witness.effects.calls)
  have hStart : ExecInvW W' sX sExec := by
    rcases hExecArm with ⟨_, hEq⟩ | ⟨d0, c0, e0, hcl0, hc0, hctx0, hrun0, hsee0, _, _⟩
    · rw [hEq]; exact ⟨hExec, Exception.restore_self W' sX.regs⟩
    · have hSeeInv : ExecInvW [.bInt .SEE] sX sExec :=
        seeRetryInv hcl0 hc0 hctx0 hrun0 hsee0 hExec
      refine ⟨hSeeInv.1, ?_⟩
      have hPerm : W'.Perm (.bInt .SEE :: W'.erase (.bInt .SEE)) :=
        List.perm_cons_erase (see_mem_execWritesFp _)
      rw [Exception.restore_perm hPerm hWriteDisj]
      change Footprint.restore ([Loc.bInt .SEE] ++ W'.erase (.bInt .SEE)) sX.regs sExec.regs = sX.regs
      rw [Exception.restore_append, hSeeInv.2, Exception.restore_self]
  have hRunOK : RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
      ((cs.prog real d.fields).run sExec) :=
    prog_runOK_execInvTS (Term := PartTakenTerm) sX W' hWriteDisj
      (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_left _ hl))
      (fun l hl => hWritesSub l (List.mem_append_left _ hl))
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        call_runOK2_of_gaps hWriteFpOK hWriteDisj ha64 hBacked c hk hI hQ hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hBacked hI)
          (memStoreArgs hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hBacked hI h)
          (fun va sz => ⟨fun hk hq => (memExclusiveArgs va sz hWriteDisj hBacked hMemX hI).1
              (mem_execWritesFp_of_mem (List.mem_append_right _ (monitor_mem_callWrites hk))) hq,
            (memExclusiveArgs va sz hWriteDisj hBacked hMemX hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hWriteFpOK hWriteDisj ha64 hBacked hI
           ⟨hOpen.1, hOpen.2.1, hOpen.2.2.1,
            fun va acc hkc => hOpen.2.2.2.1 va acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .load64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.1 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.2 va v acc (by
              -- decision 15 (`ls64Dep`) at `s`, transported to `u`: LS64 off forces LS64_V/ACCDATA off.
              have hUS : ∀ f, featureAt _ f = featureAt s.regs f := fun f =>
                (execInvW_featureAt_eq hI f).trans (hFeatS f)
              have hs : featureAt s.regs .FEAT_LS64 = false :=
                (hFeatS _).symm.trans (hLs64Off (hLs64Calls .store64BRet (by simp) hkc))
              refine ⟨(hUS _).trans ?_, (hUS _).trans ?_⟩
              · cases h : featureAt s.regs .FEAT_LS64_V with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inl h)) (by rw [hs]; decide)
              · cases h : featureAt s.regs .FEAT_LS64_ACCDATA with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inr h)) (by rw [hs]; decide))⟩)
          (fun tw _ h => timedWait_runOK2_of_premise hWriteFpOK hWriteDisj ha64 hI tw (timedWaitArgs tw hI h))
          (fun op hne h => sysCalls op hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h => userSysOtherCalls op hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hI)
          (let hO := otherCalls hWriteFpOK hWriteDisj ha64 hI
           ⟨fun op _ hq => hO.1 op hq, fun op _ hq => hO.2.1 op hq, hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        callT_runOK2_of_gaps c hQ hT (fun f o h => sysCallsT f o hI h)
          (fun op ht hne h => sysRegCallsT op ht hne hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) (hEL3 hWriteFpOK hWriteDisj) hI h)
          (fun op ht h => userSysCallsT op ht hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI)
            (fun h' hop => by subst hop; exact hintWaitArgs h' hI h) (hEL3 hWriteFpOK hWriteDisj) hI h))
      (fun e u hrk hI => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrk
        rcases hrk with hU | hS | hT | hP
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hU]) hI
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hS]) hI
        · have he : e = .Error_ExceptionTaken () := by cases e <;> simp [RaiseKind.of] at hT; rfl
          subst he
          unfold RunOK2
          refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
          simp only [IsExceptionTaken, ↓reduceIte]
          exact fun hne => absurd ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0 hne
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI)
      (cs.prog real d.fields)
      (hViewQuiet real cs hcs d.fields)
      (d.witness.effects.writes_ok cs hcs real d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv d.form d.witness hInv real cs hcs d.fields)
      (hCallArgs real cs hcs d.fields)
      sExec hStart
  rw [hRun] at hRunOK
  have hDoneW' : ExcTakenDone W' sX tE := by
    have h := (by simpa [RunOK, IsExceptionTaken] using hRunOK.2 : tE.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX tE)
    exact h hNeEl0
  obtain ⟨cls, hout, t, hsync, hedscr⟩ := excTakenDone_of_insert_see hWriteDisj hDoneW'
  exact ⟨t, cls, hout, hsync, hedscr⟩

/-! ## Non-vacuous satisfiability witness -/

/-- Concrete end-to-end witness exercising `barrier_runOK2` + `exc_runOK2_of_premise`
(`.callSupervisor`) + `excTakenDone_of_insert_see` on the pilot state (`execInv_pilot`). -/
theorem s3_partTaken_sat :
    ∃ (sX tE t : IsaWitness.Std.State) (cls : ExceptionClass),
      let p : Prog :=
        .call (fun _ => Call.barrier (.Barrier_ISB ()))
          (fun _ => .call (fun _ => Call.exc (.callSupervisor 0#16)) (fun _ => .done))
      p.run sX = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeTaken ([.bInt .SEE] ++ [.bInt .SEE]) cls sX tE ∧
      SyncEnd tE t ∧ EdscrOk t := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  have ha64 : sX.regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  let W' : Footprint := execWritesFp [.bInt .SEE]
  have hW' : WriteFpOK W' := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ (Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hWd' : W'.Pairwise Exception.Disj := by
    change ([Loc.bInt .SEE]).Pairwise Exception.Disj
    exact List.pairwise_singleton _ _
  let p : Prog :=
    .call (fun _ => Call.barrier (.Barrier_ISB ()))
      (fun _ => .call (fun _ => Call.exc (.callSupervisor 0#16)) (fun _ => .done))
  have hStart : ExecInvW W' sX sX := ⟨hExec, Exception.restore_self W' sX.regs⟩
  have hBar : (Call.barrier (.Barrier_ISB ())).run sX =
      .ok () (match (Call.barrier (.Barrier_ISB ())).run sX with | .ok _ t => t | .error _ t => t) := by
    simp only [Call.run, PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet]
  let s1 := match (Call.barrier (.Barrier_ISB ())).run sX with | .ok _ t => t | .error _ t => t
  have hI1 : ExecInvW W' sX s1 := by
    have hBarOK := barrier_runOK2 hStart (.Barrier_ISB ())
    rw [hBar] at hBarOK
    exact (runOK2_ok () s1).1 hBarOK
  have hSvc : RunOK2 (ExecInvW W' sX) (ExecW sX) (ExcTakenDone W' sX)
      ((Call.exc (.callSupervisor 0#16)).run s1) :=
    exc_runOK2_of_premise hW' ha64 hI1 (.callSupervisor 0#16) trivial
  have hEW1 := (execInv_iff.1 (execInvW_iff.1 hI1).1).1
  obtain ⟨tE, _, _, hSvcRun, _, _, _, _, _, _, _⟩ :=
    callSupervisor_call_from_s 0#16 s1 hEW1.1 hEW1.2.1.1 hEW1.2.1.2
  have hPRun : p.run sX = .error (.User (.Error_ExceptionTaken ())) tE := by
    dsimp only [p]
    rw [Prog.run_call, hBar]
    dsimp only
    rw [Prog.run_call, Call.run, Exc.run]
    dsimp only [s1] at hSvcRun
    rw [hSvcRun]
  rw [Call.run, Exc.run, hSvcRun] at hSvc
  have hDoneW' : ExcTakenDone W' sX tE := by
    simpa [RunOK2, IsExceptionTaken] using hSvc.2
  obtain ⟨cls, hout, t, hsync, hedscr⟩ := excTakenDone_of_insert_see hWd' hDoneW'
  exact ⟨sX, tE, t, cls, hPRun, hout, hsync, hedscr⟩

/-- Non-vacuous witness exercising `spAlignmentFault_runOK2` and `undefinedFault_runOK2` on `execInv_pilot`. -/
theorem s3_exc_more_sat :
    ∃ (sX tSp tUn : IsaWitness.Std.State),
      Exc.spAlignmentFault.run sX = .error (.User (.Error_ExceptionTaken ())) tSp ∧
      ExcTakenDone [.bInt .SEE] sX tSp ∧
      Exc.undefinedFault.run sX = .error (.User (.Error_ExceptionTaken ())) tUn ∧
      ExcTakenDone [.bInt .SEE] sX tUn := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  have ha64 : sX.regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_SEE
  have hStart : ExecInvW [.bInt .SEE] sX sX := ⟨hExec, Exception.restore_self [.bInt .SEE] sX.regs⟩
  have hSp := spAlignmentFault_runOK2 hW ha64 hStart
  have hUn := undefinedFault_runOK2 hW ha64 hStart
  cases hSpRun : Exc.spAlignmentFault.run sX with
  | ok _ _ =>
    obtain ⟨tSp, ht, _⟩ := spAlignmentFault_entry sX hExec.1.1 hExec.1.2.1.1 hExec.1.2.2.1 (thisInstrA64_iff.1 hExec.1.2.1.2)
    rw [hSpRun] at ht; cases ht
  | error err tSp =>
    obtain ⟨tSp', ht, _⟩ := spAlignmentFault_entry sX hExec.1.1 hExec.1.2.1.1 hExec.1.2.2.1 (thisInstrA64_iff.1 hExec.1.2.1.2)
    rw [hSpRun] at ht
    injection ht with hErr hSt
    subst hErr hSt
    rw [hSpRun] at hSp
    have hSpDone : ExcTakenDone [.bInt .SEE] sX tSp := by simpa [RunOK2, IsExceptionTaken] using hSp.2
    cases hUnRun : Exc.undefinedFault.run sX with
    | ok _ _ =>
      rw [hUnRun] at hUn
      obtain ⟨_, _, _, _, _, hEq⟩ := undef_handoff_pavalid sX hExec.1.1.1.user.el0
      simp only [Exc.run] at hUnRun
      rw [hEq] at hUnRun
      exact absurd hUnRun (by
        have hNE := undefinedFault_runOK2 hW ha64 hStart
        simp only [Exc.run, hEq, hUnRun] at hNE
        -- unreachable because AArch64_UndefinedFault always takes an exception
        obtain ⟨before, rec, hSame, hTy, hNoPa, hR⟩ := undef_handoff_pavalid sX hExec.1.1.1.user.el0
        let target := undefTarget (Regime.el2Enabled sX).1 ((Register.HCR_EL2.get sX.regs).getLsbD 27)
        have hLevels : target = 1#2 ∨ target = 2#2 := by
          unfold target undefTarget
          cases (Regime.el2Enabled sX).1 <;> cases (Register.HCR_EL2.get sX.regs).getLsbD 27 <;> simp [EL1, EL2]
        obtain ⟨tU, hTake, _⟩ := taken_of_handoff_edscr sX before target rec sX.regs._PC 0
          hExec.1.1 hExec.1.2.1.1 (encNeT16_of_execInvW hStart) hSame hLevels (fun h2 => undefTarget_el2 _ _ h2)
          (by rw [hTy]; exact (entryLivenessKind_iff _).2 (by simp)) hNoPa (by rw [hTy]; decide)
        rw [← hEq, hR, hTake] at hUnRun
        cases hUnRun)
    | error errU tUn =>
      obtain ⟨before, rec, hSame, hTy, hNoPa, hR⟩ := undef_handoff_pavalid sX hExec.1.1.1.user.el0
      let target := undefTarget (Regime.el2Enabled sX).1 ((Register.HCR_EL2.get sX.regs).getLsbD 27)
      have hLevels : target = 1#2 ∨ target = 2#2 := by
        unfold target undefTarget
        cases (Regime.el2Enabled sX).1 <;> cases (Register.HCR_EL2.get sX.regs).getLsbD 27 <;> simp [EL1, EL2]
      obtain ⟨tU, hTake, _⟩ := taken_of_handoff_edscr sX before target rec sX.regs._PC 0
        hExec.1.1 hExec.1.2.1.1 (encNeT16_of_execInvW hStart) hSame hLevels (fun h2 => undefTarget_el2 _ _ h2)
        (by rw [hTy]; exact (entryLivenessKind_iff _).2 (by simp)) hNoPa (by rw [hTy]; decide)
      have hUnEq : Exc.undefinedFault.run sX = .error (.User (.Error_ExceptionTaken ())) tU := by
        show AArch64_UndefinedFault () sX = _; rw [hR, hTake]
      rw [hUnRun] at hUnEq
      injection hUnEq with hErrU hStU
      subst hErrU hStU
      rw [hUnRun] at hUn
      have hUnDone : ExcTakenDone [.bInt .SEE] sX tUn := by simpa [RunOK2, IsExceptionTaken] using hUn.2
      exact ⟨sX, tSp, tUn, hSpRun, hSpDone, hUnRun, hUnDone⟩


end

end IsaWitness.Std.Cycle.Proof
