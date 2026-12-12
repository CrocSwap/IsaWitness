/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.WaitWalkXWfi
public import IsaWitness.Std.Cycle.Proof.HintErrorCalls
public import IsaWitness.Std.Cycle.Proof.AccessErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
import all IsaWitness.Std.Cycle.Proof.S3WaitHint
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# Error calls of WFE / WFI (burn-5, pipeline A40 R2)

The generic walks `hintWfeX_runOK2` / `hintWfiX_runOK2` at `I := ExecInvP W r`, `Is := True`, `Iw := proj r`,
`E := TakenRegs r`. The WFx trap (to EL1, to EL2 when enabled, to EL3 when present) is taken at the faulting PC
with offset 0, so the projection is kept (`faultingPC_projection`); `EndOfInstruction` ends at EL0, where
`TakenRegs` holds vacuously.
-/

open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The WFx trap from a projected execution state: taken, meeting `TakenRegs r`. -/
theorem wfxTrap_takenRegs {W : Footprint} {r u : State} (hi : ExecInvP W r u) (event : Bool) {target : BitVec 2}
    (hT : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At u.regs = true) ∨
      (target = EL3 ∧ SimdAccess.hasEL3 u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ TakenRegs r final := by
  have hw : ExecW r u := hi.1.1.1
  obtain ⟨phase, ⟨sync, enc⟩, _, _, _, _⟩ := execW_iff.1 hw
  have user := hw.1.1.user
  have cfg := execConfig_of_ready hw.1 sync
  have higher : target ≠ EL0 := by
    rcases hT with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨_, before, ⟨rec, el, hAllowed, hKind, _, np, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoffP event target u cfg higher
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

theorem execInvP_same5 {W : Footprint} {r t v : State} (h : ExecInvP W r t) (hr : v.regs = t.regs)
    (hm : v.mem = t.mem) (ht : v.tags = t.tags) : ExecInvP W r v :=
  ⟨execInvW_of_same h.1 hr hm ht, by rw [hr]; exact h.2⟩

theorem wfxTrap12_takenRegs (W : Footprint) (r : State) : WfxTrap12 (ExecInvP W r) (TakenRegs r) :=
  fun _ hi event _ hT => wfxTrap_takenRegs hi event (hT.imp_right .inl)

theorem wfxTrap3_takenRegs (W : Footprint) (r : State) :
    WfxTrap3 (ExecInvP W r) (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) := by
  intro event t hi h3 _
  obtain ⟨final, he, hf⟩ := wfxTrap_takenRegs hi event (.inr (.inr ⟨rfl, h3⟩))
  exact ⟨_, final, he, (runOK2_user _ final).2 ⟨by simp [AllowedExc, IsExceptionTaken],
    by simpa [IsExceptionTaken] using hf⟩⟩

theorem endOfInstruction_takenRegs {W : Footprint} {r t : State} (hi : ExecInvP W r t) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) (EndOfInstruction () t) := by
  have hel0 : t.regs.PSTATE.EL = 0#2 := hi.1.1.1.1.1.user.el0
  change RunOK2 _ _ _ (.error (.User (.Error_ExceptionTaken ())) t)
  exact (runOK2_user (.Error_ExceptionTaken ()) t).2 ⟨by simp [AllowedExc, IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun h => absurd hel0 h⟩

/-- `WFE` meets the terminal error obligation. -/
theorem hintWfe_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint .SystemHintOp_WFE)).run u) :=
  hintWfeX_runOK2 (I := ExecInvP W r) (fun _ h => h.1) (fun h a b c => execInvP_same5 h a b c)
    (wfxTrap12_takenRegs W r) (wfxTrap3_takenRegs W r) (fun _ h => endOfInstruction_takenRegs h)
    (fun _ _ => trivial)
    (fun _ h to => let ⟨t', e, _⟩ := waitForEvent_execW h.1.1.1 to; ⟨t', e, trivial⟩)
    (fun _ h to => let ⟨t', e, _⟩ := waitForInterrupt_execW h.1.1.1 to; ⟨t', e, trivial⟩)
    (fun _ _ => trivial) hi (Int.shiftl 1 64)

/-- `WFI` meets the terminal error obligation. -/
theorem hintWfi_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint .SystemHintOp_WFI)).run u) :=
  hintWfiX_runOK2 (I := ExecInvP W r) (fun _ h => h.1) (fun h a b c => execInvP_same5 h a b c)
    (wfxTrap12_takenRegs W r) (wfxTrap3_takenRegs W r) (fun _ h => endOfInstruction_takenRegs h)
    (fun _ _ => trivial)
    (fun _ h to => let ⟨t', e, _⟩ := waitForEvent_execW h.1.1.1 to; ⟨t', e, trivial⟩)
    (fun _ h to => let ⟨t', e, _⟩ := waitForInterrupt_execW h.1.1.1 to; ⟨t', e, trivial⟩)
    (fun _ _ => trivial) hi (Int.shiftl 1 64)

/-- Every scoped hint except `ESB` meets the terminal error obligation; `ESB` is left to `esb`. -/
theorem hint_errorOK_esb {W : Footprint} {r u : State} (h : SystemHintOp) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u (.userSys (.hint h)))
    (esb : h = .SystemHintOp_ESB →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.hint h)).run u)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.hint h)).run u) :=
  hint_errorOK h hi hq fun hh => by
    rcases hh with e | e | e
    · exact esb e
    · subst e; exact hintWfe_errorOK hi
    · subst e; exact hintWfi_errorOK hi

end
end IsaWitness.Std.Cycle.Proof
