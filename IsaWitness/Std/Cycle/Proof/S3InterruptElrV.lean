/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryVlow
public import IsaWitness.Std.Cycle.Proof.S3InterruptElr
import all IsaWitness.Std.Cycle.Proof.S3Interrupt

/-!
# Interrupt entry with ELR and low Z lanes (pipeline A40, modsys)

`takePendingInterrupts_part_outcomeV`: `takePendingInterrupts_part_outcome` plus, on the taken side, the low 128
bits of every Z register at `t` equal those at `s` (from `takeException_vlow_iesb` at the actual entry call; the
virtual SError entry state differs from `s` only in `HCR_EL2`). `takePendingInterrupts_taken_elrV`: ELR and low
lanes for every taken result. New file; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

public section

private theorem selectedInterrupt_receiptV
    (s before entry : State) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (hCfg : EntryLivenessConfig before.regs) (hEl0 : before.regs.PSTATE.EL = EL0)
    (hSameB : Drive.Same s before)
    (hChosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (hRoute : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before = next el rec before.regs._PC off entry)
    (hCtx : Iesb.EntryCtx el entry) (hQuiet : CatchQuiet entry)
    (hEdscr : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t,
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      rec.exceptype = kind ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (entry.regs._Z[i]).extractLsb' 0 128 := by
  obtain ⟨hEl, hf, sve, sme, hKind, hPA⟩ :=
    ordinaryInterrupt_route_facts kind virtual req.iesb_req supported before entry el rec
      before.regs._PC off hRoute
  have hk : EntryLivenessKind rec.exceptype := by
    rw [hKind, entryLivenessKind_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  have hLength : EntryReportReadsLength rec.exceptype → entry.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hKind, entryReportReadsLength_iff]
    rcases supported with rfl | rfl | rfl <;> simp
  obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec before.regs._PC off entry hCtx hQuiet
    (hEl.trans hEl0) (EntryLivenessConfig.congr hf sve sme hCfg) (EntryLivenessRecord.intro hk hLength hPA)
  have hObs := (Iesb.takeException_observed el rec before.regs._PC off entry hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hPcB : before.regs._PC = s.regs._PC := congrArg Regs._PC hSameB.1
  have hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t := by
    have hr := hObs.2; rwa [hPcB] at hr
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, entryPState, apply_ite ProcState.EL, ite_self]
  have hEdscrT := takeException_preserves_edscrOk el hCtx.el_ne0 rec before.regs._PC off entry t
    hCtx hQuiet hEdscr hTaken
  have hOrd : ordinaryInterruptCaller kind virtual req.iesb_req before =
      AArch64_TakeException el rec before.regs._PC off entry := by
    rw [← ordinaryInterruptRoute_agrees kind virtual req.iesb_req supported]
    exact hRoute AArch64_TakeException
  exact ⟨t, by simp only [hChosen, bind, EStateM.bind, hOrd, hTaken], hKind, hElT, hRec, hEdscrT,
    fun i => takeException_vlow_iesb el rec before.regs._PC off entry hCtx hQuiet _ t hTaken i⟩

theorem takePendingInterrupts_part_outcomeV (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
    (∃ (t entry : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t ∧
      (Drive.Same s entry ∨
        (cls = .serror ∧
          entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs)) ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) := by
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 hExec
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := hInt
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req step.user noNmi noTme
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  have user := userCtx_congr step.user same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off step.off
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := Decode.catchQuiet_of_off s before step.off same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) : VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact Decode.exceptionEntry_ctx_of_available entry entry (same_refl' entry)
      (userCtx_congr user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  cases arm with
  | quiet =>
    exact Or.inl ⟨before, by rw [result]; rfl, same⟩
  | physicalIrq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT, hV⟩ :=
      selectedInterrupt_receiptV s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, el, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      el_cases el target.1, hElT, hRec, .inl hSameE, hEdscrT, fun i => by rw [hV i, hSameE.1]⟩
  | physicalFiq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT, hV⟩ :=
      selectedInterrupt_receiptV s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, el, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      el_cases el target.1, hElT, hRec, .inl hSameE, hEdscrT, fun i => by rw [hV i, hSameE.1]⟩
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT, hV⟩ :=
      selectedInterrupt_receiptV s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, EL1, rec, 0x80, .irq, hTaken, .inl rfl, by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inl hSameE, hEdscrT, fun i => by rw [hV i, hSameE.1]⟩
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT, hV⟩ :=
      selectedInterrupt_receiptV s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact hEdscr)
    exact Or.inr ⟨t, entry, EL1, rec, 0x100, .fiq, hTaken, .inr (.inl rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inl hSameE, hEdscrT, fun i => by rw [hV i, hSameE.1]⟩
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, regs, route⟩ :=
      virtualSErrorCut before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have hRegsS : entry.regs =
        Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs := by
      rw [regs]; unfold afterVirtualSError; rw [same.1]
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    have hEdscrE : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
      rw [hRegsS]; exact hEdscr
    obtain ⟨t, hTaken, hKind, hElT, hRec, hEdscrT, hV⟩ :=
      selectedInterrupt_receiptV s before entry req .Exception_SError true EL1 rec 0x180 (.inr (.inr rfl))
        beforeCfg user.el0 same result route hCtx entryQuiet hEdscrE
    exact Or.inr ⟨t, entry, EL1, rec, 0x180, .serror, hTaken, .inr (.inr rfl), by rw [hKind]; rfl,
      .inl rfl, hElT, hRec, .inr ⟨rfl, hRegsS⟩, hEdscrT, fun i => by rw [hV i, hRegsS]; rfl⟩

theorem takePendingInterrupts_taken_elrV (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (t : State) (hrun : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  rcases takePendingInterrupts_part_outcomeV s req hExec hInt hEdscr with ⟨t', h, -⟩ | ⟨t', entry, el, rec, off, cls, h, -, -, -, hEL, hR, -, -, hV⟩
  · rw [hrun] at h; cases h
  · rw [hrun] at h
    cases h
    obtain ⟨q, d, _, helr, _⟩ := hR
    exact ⟨by rw [hEL]; exact helr, hV⟩

end

end IsaWitness.Std.Cycle.Proof
