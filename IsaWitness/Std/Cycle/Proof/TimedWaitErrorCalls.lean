/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.TimedWalkXWfi
public import IsaWitness.Std.Cycle.Proof.UserSysErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Defs
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Base.Schema.Defs

/-!
# ErrorCalls of the timed waits WFET / WFIT (burn-5, pipeline A40 timedWait)

The generic timed walks at `I := ExecInvP W r`, `Iw := proj r`, `E := TakenRegs r`. A timed wait is not terminal:
its normal results keep `ExecInvP W r`, given that the call footprint holds the wait-state locations (`hWait`) and is
pairwise disjoint (`hWd`), the hypotheses of the existing timed-wait proofs. The wait-state locations are disjoint from
`userLocs`, so the projection is kept.
-/

open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem waitStateLocs_disj_user : ∀ a ∈ userLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by
  unfold userLocs; decide +kernel

theorem execInvP_set_waitLoc {W : Footprint} {r u : State} (hWd : W.Pairwise Exception.Disj) {loc : Loc}
    (hl : loc ∈ waitStateLocs) (hlW : loc ∈ W) (g : Regs → Regs) (hfr : Footprint.Frames [loc] g)
    (hi : ExecInvP W r u) : ExecInvP W r { u with regs := g u.regs } := by
  refine ⟨execInvW_set_waitLoc hWd hl hlW g hfr hi.1, fun k hk => ?_⟩
  exact LocAlg.agreeAt_trans (hi.2 k hk) (LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l' hl' => by
    simp only [List.mem_singleton] at hl'; rw [hl']; exact waitStateLocs_disj_user k hk loc hl) u.regs))

theorem waitForEvent_execInvP {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {r u : State} (hI : ExecInvP W r u) (timeout : Int) :
    ∃ t, WaitForEvent timeout u = .ok () t ∧ ExecInvP W r t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hSl : Loc.bBool .IsWFEsleep ∈ W := hWait _ (by decide)
  have hDm : Loc.bBitVec_32 ._DormantCtlReg ∈ W := hWait _ (by decide)
  have hStep : ∀ (v : State), ExecInvP W r v →
      ExecInvP W r
        { { v with regs := Register.IsWFEsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFEsleep.set true v.regs)) 10 10 1#1)
            (Register.IsWFEsleep.set true v.regs) } := fun v hv =>
    execInvP_set_waitLoc hWd (by decide) hDm _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 10 10 1#1))
      (execInvP_set_waitLoc hWd (by decide) hSl _ (frames_isWFEsleep true) hv)
  cases hEv : (Register.EventRegister.get u.regs == 1#1) <;>
    cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForEvent, IsEventRegisterSet, HaveFeatWFxT, feature_run, hEv, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execInvP_same5 hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execInvP_same5 hI rfl rfl rfl)

theorem waitForInterrupt_execInvP {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {r u : State} (hI : ExecInvP W r u) (timeout : Int) :
    ∃ t, WaitForInterrupt timeout u = .ok () t ∧ ExecInvP W r t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hSl : Loc.bBool .IsWFIsleep ∈ W := hWait _ (by decide)
  have hDm : Loc.bBitVec_32 ._DormantCtlReg ∈ W := hWait _ (by decide)
  have hStep : ∀ (v : State), ExecInvP W r v →
      ExecInvP W r
        { { v with regs := Register.IsWFIsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFIsleep.set true v.regs)) 0 0 1#1)
            (Register.IsWFIsleep.set true v.regs) } := fun v hv =>
    execInvP_set_waitLoc hWd (by decide) hDm _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 0 0 1#1))
      (execInvP_set_waitLoc hWd (by decide) hSl _ (frames_isWFIsleep true) hv)
  cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForInterrupt, HaveFeatWFxT, feature_run, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execInvP_same5 hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execInvP_same5 hI rfl rfl rfl)

/-- The timed WFx trap from a projected execution state: taken, meeting `TakenRegs r`. -/
theorem wfxTrapT_takenRegs {W : Footprint} {r u : State} (hi : ExecInvP W r u) (event : Bool) {target : BitVec 2}
    (hT : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At u.regs = true) ∨
      (target = EL3 ∧ SimdAccess.hasEL3 u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ TakenRegs r final := by
  have hw : ExecW r u := hi.1.1.1
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 hw
  have user := hw.1.1.user
  have cfg := execConfig_of_ready hw.1 sync
  have higher : target ≠ EL0 := by
    rcases hT with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨_, before, ⟨rec, el, hAllowed, hKind, _, np, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoff event target u cfg higher
  have tgt : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At u.regs = true) ∨
      (el = EL3 ∧ SimdAccess.hasEL3 u.regs = true) := by
    rcases hAllowed with h2 | rfl
    · exact .inr (.inl h2)
    · exact hT
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := tgt.imp_right (Or.imp And.left And.left)
  have av : haveEL u.regs el = true := by
    rcases tgt with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rfl
    · exact el2Enabled_haveEL u (el2Enabled_of_el2At user h)
    · exact (SimdAccess.haveEL3_eq u.regs user.noAArch32Above).trans h
  have on2 : el = EL2 → (el2Enabled u).1 = true := by
    rcases tgt with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · intro e; cases e
    · exact fun _ => el2Enabled_of_el2At user h
    · intro e; cases e
  have live : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  obtain ⟨out, taken, ep, _⟩ := takeException_taken_any el lvl rec u.regs._PC 0 u before
    phase sync (by rw [thisInstrA64_iff.1 enc]; intro e; cases e) same av on2
    ((entryLivenessKindExt_iff _).2 (.inl live)) np
  have proj := (faultingPC_projection phase sync same lvl av on2 taken).2.2.2.1
  exact ⟨out, hEq.trans taken, fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem endOfInstruction_takenRegsI {W : Footprint} {r t : State} {Is : State → Prop} (hi : ExecInvP W r t) :
    RunOK2 Is (fun v => projRegs v = projRegs r) (TakenRegs r) (EndOfInstruction () t) := by
  have hel0 : t.regs.PSTATE.EL = 0#2 := hi.1.1.1.1.1.user.el0
  change RunOK2 _ _ _ (.error (.User (.Error_ExceptionTaken ())) t)
  exact (runOK2_user (.Error_ExceptionTaken ()) t).2 ⟨by simp [AllowedExc, IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun h => absurd hel0 h⟩

theorem wfxTrap12T_takenRegs (W : Footprint) (r : State) : WfxTrap12T (ExecInvP W r) (TakenRegs r) :=
  fun _ hi event _ hT => wfxTrapT_takenRegs hi event (hT.imp_right .inl)

theorem wfxTrap3T_takenRegs (W : Footprint) (r : State) :
    WfxTrap3T (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) := by
  intro event t hi h3 _
  obtain ⟨final, he, hf⟩ := wfxTrapT_takenRegs hi event (.inr (.inr ⟨rfl, h3⟩))
  exact ⟨_, final, he, (runOK2_user _ final).2 ⟨by simp [AllowedExc, IsExceptionTaken],
    by simpa [IsExceptionTaken] using hf⟩⟩

/-- `WFET` / `WFIT` meet the non-terminal error obligation. -/
theorem timedWait_errorOK {W : Footprint} {r u : State} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) (tw : TimedWait) (hi : ExecInvP W r u) :
    RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.timedWait tw)).run u) := by
  have hClr : ∀ t, ExecInvP W r t → ExecInvP W r { t with regs := Register.EventRegister.set 0#1 t.regs } :=
    fun _ h => execInvP_set_waitLoc hWd (by decide) (hWait _ (by decide)) _ (frames_eventReg 0#1) h
  cases tw with
  | event timeout =>
    exact hintWfeTimedX_runOK2 (I := ExecInvP W r) (fun _ h => h.1) (fun h a b c => execInvP_same5 h a b c)
      (wfxTrap12T_takenRegs W r) (wfxTrap3T_takenRegs W r) (fun _ h => endOfInstruction_takenRegsI h)
      (fun _ h to => waitForEvent_execInvP hWd hWait h to) (fun _ h to => waitForInterrupt_execInvP hWd hWait h to)
      hClr hi timeout.toNat
  | interrupt timeout =>
    exact hintWfiTimedX_runOK2 (I := ExecInvP W r) (fun _ h => h.1) (fun h a b c => execInvP_same5 h a b c)
      (wfxTrap12T_takenRegs W r) (wfxTrap3T_takenRegs W r) (fun _ h => endOfInstruction_takenRegsI h)
      (fun _ h to => waitForEvent_execInvP hWd hWait h to) (fun _ h to => waitForInterrupt_execInvP hWd hWait h to)
      hClr hi timeout.toNat

/-- **ErrorCalls of the timed waits** under `PartTakenTerm` (where they are not terminal). -/
theorem timedWaitErrorCalls (W : Footprint) (r : State) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) : ErrorCalls W [.timedWait] r @PartTakenTerm := by
  intro α a u hk hi _
  cases a with
  | userSys op =>
    cases op with
    | timedWait tw => exact ⟨fun _ => timedWait_errorOK hWd hWait tw hi, fun h => absurd h (by simp [PartTakenTerm])⟩
    | _ => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
