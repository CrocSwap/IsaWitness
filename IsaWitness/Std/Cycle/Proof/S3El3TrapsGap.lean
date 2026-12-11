/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3El3Traps
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3CensusFpCore
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3El3Traps
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Proof.S3SyncEnd
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-!
# S3: exception entry to EL3 from an EL0 call state (the `el3Traps` tail)

The synchronous-entry bridge of `S3ExcCallsTransport` / `S3ExcCallsRunOK` is stated for EL1 / EL2 targets. Its
restriction is only `el ≠ EL0` plus the write-footprint fact, which `WriteFpOK` gives at EL1 / EL2 only. These
copies take any target in `{EL1, EL2, EL3}` and the entry-footprint fact at that target as a hypothesis:

* `takeException_taken_any`: `AArch64_TakeException el rec ret off` from a state `Same` to an EL0 strong state ends
  taken, with the transported receipt, a ready epilogue and `_EDSCR` preserved.
* `excTakenDone_of_receipt_any`: such a receipt from a call state in `ExecInvW` is `ExcTakenDone`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

/-- `AArch64_TakeException` to `EL1`, `EL2` or `EL3` from a state `Same` to an EL0 strong state. -/
theorem takeException_taken_any (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s before : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) (same : Drive.Same s before)
    (hAvail : haveEL s.regs el = true) (hEl2 : el = 2#2 → (el2Enabled s).1 = true)
    (hKindL : EntryLivenessKindExt rec.exceptype) (hNoPa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec ret off before = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hne : el ≠ EL0 := by rcases hel with rfl | rfl | rfl <;> decide
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_available s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hne hAvail hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  have hEl0 : before.regs.PSTATE.EL = EL0 := by rw [same.1]; exact hExec.1.user.el0
  have hCfgB : EntryLivenessConfig before.regs := same.1 ▸ hSync.1
  have hEncB : before.regs.__ThisInstrEnc ≠ .__T16 := by rw [same.1]; exact hEnc
  have hT : ∃ t, AArch64_TakeException el rec ret off before = .error (.User (.Error_ExceptionTaken ())) t := by
    rcases hKindL with hBase | hSveSme
    · exact takeException_el0_taken el rec ret off before hCtx hQuiet hEl0 hCfgB ⟨hBase, fun _ => hEncB, hNoPa⟩
    · exact takeException_el0_taken_sveSme el rec ret off before hCtx hQuiet hEl0 hCfgB hEncB hSveSme hNoPa
  obtain ⟨t, hTaken⟩ := hT
  have hObs := (Iesb.takeException_observed el rec ret off before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hRec := hObs.2
  have hEp : CycleEpilogueReady t :=
    entry_epilogue_of_exec_at (cycleExecReady_of_same hExec same) hRec
      (by rcases hel with rfl | rfl | rfl <;> decide) (fun h2 => by
        have hOn : (el2Enabled before).1 = true :=
          (el2Enabled_congr s before same.1 hExec.1.user.noAArch32Above.2.2).trans (hEl2 h2)
        exact ⟨(el2Enabled before).2, by rw [el2Enabled_run, hOn]⟩)
  have hEdscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
    have hE := takeException_preserves_edscr el hCtx.el_ne0 rec ret off before t hCtx hQuiet hTaken
    rwa [same.1] at hE
  have hRecS0 := receipt_transport [] (List.nil_sublist _) el rec ret off hne s before t
    hExec.1.user.aarch64 same.1 same.2.1 same.2.2.1 hRec
  have hRecS : Iesb.Receipt Iesb.entrySub el rec ret off s t := by
    simpa only [List.append_nil] using hRecS0
  exact ⟨t, hTaken, hEp, hRecS, hEdscr⟩

private theorem entryFp_disj_shouldAdvanceIT_any (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    ∀ l ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
  rcases hel with rfl | rfl | rfl <;> decide

private theorem entryFp_disj_thisInstrEnc_any (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    ∀ l ∈ entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
      LocAlg.overlap (.field .__ThisInstrEnc) l = false := by
  rcases hel with rfl | rfl | rfl <;> decide

/-- A taken synchronous exception to `EL1`, `EL2` or `EL3` from a call state in `ExecInvW`, given the entry footprint
with the write footprint at that target, is `ExcTakenDone`. -/
theorem excTakenDone_of_receipt_any {W : Footprint} {sX u tE : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u)
    {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (hX : W.Pairwise Disj) (hXn : W.Nodup)
    (hFp : (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el W).Pairwise Disj ∧ (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el W).Nodup)
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hEp : CycleEpilogueReady tE)
    (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec ret off u tE)
    (hEdscr : Register._EDSCR.get tE.regs = Register._EDSCR.get u.regs) :
    ExcTakenDone W sX tE := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 h
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨_, ⟨_, a64enc⟩, kernel, hIT, _, hTI⟩ := execW_iff.1 hEW
  obtain ⟨hd, hn⟩ := hFp
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl | rfl <;> decide
  have hEL : tE.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hRestore : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore
      u.regs tE.regs = u.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    exact h6
  have hNoIT_tE : Register.ShouldAdvanceIT.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj (entryFp_disj_shouldAdvanceIT_any el hel) hRestore
    have hf : tE.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.ShouldAdvanceIT) hc
    change tE.regs.ShouldAdvanceIT = false
    rw [hf]; exact hIT
  have hA64_tE : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
    have hc := copy_eq_of_restore_disj (entryFp_disj_thisInstrEnc_any el hel) hRestore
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
  exact ⟨el, rec, ret, off, hel, rfl, hEL,
    S3CensusFpCore.receipt_transport_dedup W el rec ret off hne sX u tE hX hXn hd hn ha64 hAgree hres
      (Cycle.takenMem_of_inv hTI) hRec,
    fun hf => by rw [hNoFar] at hf; cases hf⟩


/-! ## The `el3Traps` gap: each `EL3TrapCallR` call ends in a taken entry -/

/-- The entry footprint with the write footprint `W` at EL3 (the EL3 analogue of `WriteFpOK`). -/
private abbrev WriteFpOK3 (W : Footprint) : Prop :=
  (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧ (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup

private theorem fp_any {W : Footprint} (hW : WriteFpOK W) (hW3 : WriteFpOK3 W) (el : BitVec 2)
    (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el W).Pairwise Disj ∧ (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el W).Nodup := by
  rcases hel with rfl | rfl | rfl
  · exact hW.1 _ (by decide)
  · exact hW.1 _ (by decide)
  · exact hW3

private theorem haveEL3_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    haveEL u.regs EL3 = true := by
  have h' := ((cycleExecReady_iff u).1 (execInv_iff.1 (execInvW_iff.1 hI).1).1.1).2
  unfold NonSecureCycle at h'
  exact h'.2.1

/-- A call whose run hands off to `AArch64_TakeException el` (EL1–EL3) from a state `Same` to the call state. -/
private theorem runOK2_of_take {W : Footprint} (hW : WriteFpOK W) (hW3 : WriteFpOK3 W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) {m : SailM Unit}
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (before : State) (same : Drive.Same u before) (hAvail : haveEL u.regs el = true)
    (hEl2 : el = 2#2 → (el2Enabled u).1 = true) (hKindL : EntryLivenessKindExt rec.exceptype)
    (hNoPa : rec.pavalid = false) (hRepFar : Exception.reportsFar rec.exceptype = false)
    (hRouted : m u = AArch64_TakeException el rec ret off before) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  obtain ⟨t, hT, hEp, hRec, hEd⟩ := takeException_taken_any el hel rec ret off u before hEW.1 hEW.2.1.1
    (encNeT16_of_execInvW hI) same hAvail hEl2 hKindL hNoPa
  rw [hRouted, hT]
  exact runOK2_taken (excTakenDone_of_receipt_any ha64 hI hel hW.2.1 hW.2.2 (fp_any hW hW3 el hel) hEp hRepFar hRec hEd)

/-- **The `el3Traps` gap** (with the EL3 entry footprint `WriteFpOK3 W`): every EL3 trap call `PartTaken` admits
(`EL3TrapCall`: FP / SVE-SME / AS0; `EL3RouteTrap`: userSys FP, WFx) ends in a taken entry. -/
theorem el3Traps_of_writeFpOK3 {W : Footprint} {sX u : State} (e : Exc)
    (hW : WriteFpOK W)
    (hW3 : (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧ (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (h : EL3TrapCallR u e) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u) := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hExec := hEW.1
  have hSync := hEW.2.1.1
  have h3 := haveEL3_of_execInvW hI
  have hNo2 : (3#2 : BitVec 2) = 2#2 → (el2Enabled u).1 = true := fun h => absurd h (by decide)
  change RunOK2 _ _ _ (Exc.run e u)
  unfold EL3TrapCallR at h
  rcases h with h | h
  · cases e with
    | fpAccessTrap el =>
      obtain ⟨rfl, _⟩ := h
      obtain ⟨_, before, ⟨rec, el', hRoute, _, hNoPa, rfl⟩, same, hRouted⟩ :=
        fpAccessTrap_handoff 3#2 u (execConfig_of_ready hExec hSync)
      have hKind : rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_AdvSIMDFPAccessTrap := by
        rcases hRoute with ⟨_, _, hk⟩ | ⟨_, hk⟩
        · exact Or.inl hk
        · exact Or.inr hk
      have hKindL : EntryLivenessKindExt rec.exceptype :=
        Or.inl (by rcases hKind with hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp)))
      have hRepFar : Exception.reportsFar rec.exceptype = false := by
        rcases hKind with hk | hk <;> (rw [hk]; rfl)
      rcases hRoute with ⟨rfl, hAt, _⟩ | ⟨rfl, _⟩
      · have hOn := el2Enabled_of_el2At hExec.1.user hAt
        exact runOK2_of_take hW hW3 ha64 hI EL2 (Or.inr (Or.inl rfl)) rec _ 0 before same
          (el2Enabled_haveEL u hOn) (fun _ => hOn) hKindL hNoPa hRepFar hRouted
      · exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec _ 0 before same h3 hNo2
          hKindL hNoPa hRepFar hRouted
    | takeException el rec ret off =>
      obtain ⟨rfl, _, hKindL, hNoPa, hRepFar, _⟩ := h
      exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec ret off u (same_refl' u) h3 hNo2
        hKindL hNoPa hRepFar rfl
    | _ => exact h.elim
  · cases e with
    | systemAccessTrap el ec =>
      obtain ⟨rfl, rfl, _⟩ := h
      obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
        systemTrapClasses_handoff 3#2 7 u hExec.1.user.el0 (by decide) h3 hExec.1.user.aarch64
          hExec.1.user.aa64el0 (Or.inr (Or.inl rfl))
      have hKindL : EntryLivenessKindExt rec.exceptype :=
        Or.inl (by rcases hKind with hk | hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp)))
      have hRepFar : Exception.reportsFar rec.exceptype = false := by
        rcases hKind with hk | hk | hk <;> (rw [hk]; rfl)
      exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec _ 0 before same h3 hNo2
        hKindL hNoPa hRepFar hRouted
    | takeException el rec ret off =>
      obtain ⟨rfl, _, hKindL, hNoPa, hRepFar, _⟩ := h
      exact runOK2_of_take hW hW3 ha64 hI 3#2 (Or.inr (Or.inr rfl)) rec ret off u (same_refl' u) h3 hNo2
        hKindL hNoPa hRepFar rfl
    | _ => exact h.elim


/-! ## `hW3` from the gap footprint shape (`GapFp`) and `WriteFpOK` -/

private theorem entryFp_append (el : BitVec 2) (A B : Footprint) :
    entryFootprint el (A ++ B) = entryFootprint el A ++ B := by
  unfold entryFootprint; simp only [List.append_assoc]

private theorem e3_sub : ∀ a ∈ entryFootprint 3#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe),
    a ∈ entryFootprint 1#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe) ∨
      a ∈ [Loc.bBitVec_64 .ELR_EL3, .bBitVec_64 .SPSR_EL3, .bBitVec_64 .ESR_EL3, .bBitVec_64 .FAR_EL3] := by
  decide +kernel

private theorem e3_own : (entryFootprint 3#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).Pairwise Disj ∧
    (entryFootprint 3#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).Nodup := by
  unfold Exception.Disj; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem four_disj : ∀ a ∈ [Loc.bBitVec_64 .ELR_EL3, .bBitVec_64 .SPSR_EL3, .bBitVec_64 .ESR_EL3, .bBitVec_64 .FAR_EL3],
    ∀ b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++ [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE], Disj a b ∧ a ≠ b := by
  unfold Exception.Disj; decide +kernel

private theorem mem_gapFp {ws : List Loc} {cs : List CallKind} (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) {b : Loc}
    (hb : b ∈ execWritesFp (ws ++ callWrites cs)) :
    b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++ [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE] := by
  unfold execWritesFp at hb
  rcases List.mem_insert_iff.1 hb with rfl | hb
  · simp
  rcases List.mem_append.1 hb with hb | hb
  · exact List.mem_append_left _ (List.mem_append_left _ (hws b hb))
  · unfold callWrites at hb
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hb)
    cases k <;> simp_all [callKindWrites]

/-- The EL3 entry footprint fact from the gap footprint shape `GapFp W` (its unfolding) and `WriteFpOK W`. -/
private theorem gap_e1_e3 : ∀ b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++
      [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE],
    b ∈ S3CensusFpCore.entryFp 1#2 → b ∈ S3CensusFpCore.entryFp 3#2 := by
  decide +kernel

theorem writeFpOK3_of_gapFp {W : Footprint}
    (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) :
    (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧ (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup := by
  obtain ⟨hWd, hWx, hWn⟩ := hW
  obtain ⟨ws, cs, rfl, hws⟩ := hF
  have h1 := hWd 1#2 (by decide)
  obtain ⟨_, _, pX⟩ := List.pairwise_append.1 h1.1
  have nX := (List.nodup_append.1 h1.2).2.2
  have cross : ∀ a ∈ S3CensusFpCore.entryFp 3#2, ∀ b ∈ S3CensusFpCore.dedupFp 3#2 (execWritesFp (ws ++ callWrites cs)),
      Disj a b ∧ a ≠ b := by
    intro a ha b hb
    obtain ⟨hbW, hb3⟩ := List.mem_filter.1 hb
    have hb3' : b ∉ S3CensusFpCore.entryFp 3#2 := by simpa using hb3
    have hb1 : b ∈ S3CensusFpCore.dedupFp 1#2 (execWritesFp (ws ++ callWrites cs)) :=
      List.mem_filter.2 ⟨hbW, by simpa using fun h => hb3' (gap_e1_e3 b (mem_gapFp hws hbW) h)⟩
    rcases e3_sub a ha with h | h
    · exact ⟨pX a h b hb1, nX a h b hb1⟩
    · exact four_disj a h b (mem_gapFp hws hbW)
  exact ⟨List.pairwise_append.2 ⟨e3_own.1, hWx.filter _, fun a ha b hb => (cross a ha b hb).1⟩,
    List.nodup_append.2 ⟨e3_own.2, hWn.filter _, fun a ha b hb => (cross a ha b hb).2⟩⟩

/-- **The `el3Traps` gap** at its `S3GapTypes` shape (`GapEl3Traps`, with `GapCtx` / `GapFp` unfolded; `GapCtx`
is not used). -/
theorem el3Traps_of_gapFp {W : Footprint} {sX u : State} (e : Exc)
    (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) (_hD : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (h : EL3TrapCallR u e) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u) :=
  el3Traps_of_writeFpOK3 e hW (writeFpOK3_of_gapFp hF hW) ha64 hI h


/-- Satisfiability of `el3Traps_of_writeFpOK3`'s and `el3Traps_of_gapFp`'s full hypothesis sets on the pilot state: `W = [SEE]`, and an EL3 AS0
trap (`SCR_EL3.EnAS0 = 0` there) taken as an uncategorized exception. -/
theorem s3_el3TrapsGap_sat :
    ∃ (W : Footprint) (sX u : State) (e : Exc),
      WriteFpOK W ∧
      ((S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧ (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup) ∧
      (∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs) ∧
      W.Pairwise Exception.Disj ∧
      sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ EL3TrapCallR u e ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hW3 : (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 [.bInt .SEE]).Pairwise Disj ∧
      (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 [.bInt .SEE]).Nodup := by
    unfold Exception.Disj S3CensusFpCore.dedupFp S3CensusFpCore.entryFp; exact ⟨by decide +kernel, by decide +kernel⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  let rec0 : ExceptionRecord := { (default : ExceptionRecord) with exceptype := .Exception_Uncategorized, pavalid := false }
  have hAs0 : EL3As0Trap (witState witMemMapped).regs := by unfold EL3As0Trap; decide +kernel
  have hCall : EL3TrapCallR (witState witMemMapped) (.takeException 3#2 rec0 0#64 0) :=
    Or.inl ⟨rfl, Or.inr hAs0, Or.inl ((entryLivenessKind_iff _).2 (by simp [rec0])), rfl, rfl, rfl⟩
  have hF : ∃ (ws : List Loc) (cs : List CallKind),
      [Loc.bInt .SEE] = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs :=
    ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil⟩
  have hD : [Loc.bInt .SEE].Pairwise Exception.Disj := List.pairwise_singleton _ _
  exact ⟨_, _, _, _, hW, hW3, hF, hD, ha64, hStart, hCall, el3Traps_of_gapFp _ hF hW hD ha64 hStart hCall⟩



end

end IsaWitness.Std.Cycle.Proof
