/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemBarrierNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 10000

theorem gb10_dmb_noME {real : Type} [SailReal real] (x : Dmb.Fields) (s : State)
    (ready : UserReady Dmb.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Dmb.encode x)) s :=
  dmb_noME x s ready debug (gb10_takenBtiEdge_of_matches [4096,4097] s ready debug encoding matched)

theorem gb10_bti_noME {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (BTI.encode x)) s := by
  apply bti_noME x s ready debug
  let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  have user : Debug.UserCtx u := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have quiet : CatchQuiet u := by
    have source := catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact source
  have latch : ThisInstrA64 u.regs :=
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chip : MatchesChipFull gb10 u.regs := matched
  have halted : haltedAt s.regs = false := haltedAt_of_off debug
  apply (takenBtiEdge_iff u).2
  intro _ _
  obtain ⟨finish, actual⟩ := gb10_branchTargetException_taken (pcBits u) u user
    halted quiet latch chip
  exact ⟨.Error_ExceptionTaken (), finish, actual, rfl⟩

private theorem brkLeaf_noME (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
    let u := if featureAt t.regs .FEAT_BTI then
      {t with regs := Register.BTypeCompatible.set true t.regs} else t
    NoME (AArch64_SoftwareBreakpoint x.imm16) u ∧ NoSee (AArch64_SoftwareBreakpoint x.imm16 u) := by
  let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have user : Debug.UserCtx t := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have quiet : CatchQuiet t := by
    have source := catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact source
  have latch := (thisInstrA64_iff (r := s.regs)).1 encoding
  have halted : haltedAt s.regs = false := haltedAt_of_off debug
  have plain := gb10_softwareBreakpoint_taken x.imm16 t cfg user halted quiet
    (thisInstrA64_iff.2 latch) matched
  let u : State := {t with regs := Register.BTypeCompatible.set true t.regs}
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have userU : Debug.UserCtx u := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := user
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have flagged := gb10_softwareBreakpoint_taken x.imm16 u cfgU userU
    halted (by unfold CatchQuiet at *; exact quiet) (thisInstrA64_iff.2 latch) matched
  suffices terminal : ∃ final, AArch64_SoftwareBreakpoint x.imm16
      (if featureAt t.regs .FEAT_BTI then u else t) = .error (.User (.Error_ExceptionTaken ())) final by
    obtain ⟨final, actual⟩ := terminal
    refine ⟨noME_iff.2 ?_, by rw [actual]; rfl⟩
    intro e w h
    rw [actual] at h
    cases h
    exact ⟨_, rfl⟩
  cases enabled : featureAt t.regs .FEAT_BTI
  · simpa only [enabled, Bool.false_eq_true, ↓reduceIte] using plain
  · simpa only [enabled, ↓reduceIte] using flagged

theorem gb10_brk_noME {real : Type} [SailReal real] (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Brk.encode x)) s :=
  brk_noME x s ready debug (brkLeaf_noME x s ready debug encoding matched)


private theorem checkSystemAccess_run_noTme (op0 : BitVec 2) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (dir : BitVec 1)
    (s : State) (noTme : featureAt s.regs .FEAT_TME = false) :
    AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir s = .ok () s := by
  simp only [AArch64_CheckSystemAccess, HaveTME, bind, EStateM.bind, feature_run,
    noTme, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

private theorem sevlLeaf_noME (s : State) :
    NoME (execute_aarch64_instrs_system_hints .SystemHintOp_SEVL) s ∧
      NoSee (execute_aarch64_instrs_system_hints .SystemHintOp_SEVL s) := by
  let t : State := {s with regs := Register.EventRegister.set 1#1 s.regs}
  have actual : execute_aarch64_instrs_system_hints .SystemHintOp_SEVL s = .ok () t := rfl
  exact ⟨noME_of_ok actual, by rw [actual]; trivial⟩


theorem gb10_mrs_access_run (x : Mrs.Fields) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    Mrs.access x s = .ok () s :=
  checkSystemAccess_run_noTme _ _ _ _ _ _ _ s (gb10_no_tme matched)

theorem gb10_sys_access_run (x : Sys.Fields) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    Sys.access x s = .ok () s :=
  checkSystemAccess_run_noTme _ _ _ _ _ _ _ s (gb10_no_tme matched)

theorem gb10_mrs_noME_of_execute {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (execute :
      let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      NoME (Mrs.execute x) t ∧ NoSee (Mrs.execute x t)) :
    NoME (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have out : Mrs.access x t = .ok () t := gb10_mrs_access_run x t matched
  refine mrs_noME x s ready debug (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    ⟨noME_of_ok out, by rw [out]; trivial⟩ ?_
  change ∀ u, Mrs.access x t = .ok () u → NoME (Mrs.execute x) u ∧ NoSee (Mrs.execute x u)
  intro u hu
  rw [out] at hu
  cases hu
  exact execute

theorem gb10_sys_noME_of_execute {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (execute :
      let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      NoME (Sys.execute x) t ∧ NoSee (Sys.execute x t)) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  let t : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have out : Sys.access x t = .ok () t := gb10_sys_access_run x t matched
  refine sys_noME x s ready debug (gb10_takenBtiEdge_of_matches [] s ready debug encoding matched)
    ⟨noME_of_ok out, by rw [out]; trivial⟩ ?_
  change ∀ u, Sys.access x t = .ok () u → NoME (Sys.execute x) u ∧ NoSee (Sys.execute x u)
  intro u hu
  rw [out] at hu
  cases hu
  exact execute

private theorem hint_call_kind {crm : BitVec 4} {op2 : BitVec 3} {op : SystemHintOp}
    (isCall : Hint.kind crm op2 = .call op) :
    op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI ∨ op = .SystemHintOp_SEVL := by
  unfold Hint.kind at isCall
  split at isCall <;> try contradiction
  all_goals cases isCall <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)


theorem gb10_hint_noME_of_wait_and_retry {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (wait : let t := hintRetryState s
      ∀ op, (op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI) →
        NoME (execute_aarch64_instrs_system_hints op) t ∧
          NoSee (execute_aarch64_instrs_system_hints op t))
    (retry : let t := hintRetryState s
      ∀ name, Hint.kind x.CRm x.op2 = .see name →
        NoME (ExecuteA64 (real := real) (Hint.encode x)) t) :
    NoME (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s := by
  rw [hintRetryState_eq] at wait retry
  refine hint_noME x s ready debug (gb10_takenBtiEdge_of_matches [4018] s ready debug encoding matched) ?_ retry
  rw [← hintRetryState_eq] at wait ⊢
  change ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoME (execute_aarch64_instrs_system_hints op) (hintRetryState s) ∧
      NoSee (execute_aarch64_instrs_system_hints op (hintRetryState s))
  intro op selected
  rcases hint_call_kind selected with wfe | wfi | rfl
  · exact wait op (.inl wfe)
  · exact wait op (.inr wfi)
  · exact sevlLeaf_noME _



theorem gb10_wfxTrap_taken (event : Bool) (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (route : target = EL1 ∨ (target = EL2 ∧ el2At s.regs = true) ∨
      (target = EL3 ∧ hasEL3 s.regs = true)) :
    ∃ final, AArch64_WFxTrap (wfxType event) target s = .error (.User (.Error_ExceptionTaken ())) final := by
  have higher : target ≠ EL0 := by
    rcases route with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨_, before, ⟨record, actual, selected, kind, _, noPa, rfl⟩, same, exactRoute⟩ :=
    wfxTrap_handoff event target s cfg higher
  have levels : actual = EL1 ∨ actual = EL2 ∨ actual = EL3 := by
    rcases selected with ⟨h, _⟩ | rfl
    · exact .inr (.inl h)
    · rcases route with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have el2 (isEL2 : actual = EL2) : (el2Enabled s).1 = true := by
    rw [← el2At_eq s cfg]
    rcases selected with ⟨_, on⟩ | rfl
    · exact on
    · subst actual
      rcases route with impossible | ⟨_, on⟩ | ⟨impossible, _⟩
      · exact absurd impossible (by decide)
      · exact on
      · exact absurd impossible (by decide)
  obtain ⟨final, terminal⟩ := routedEntry_taken actual record s before same user halted quiet encoding
    matched levels el2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨final, exactRoute.trans terminal⟩


end IsaWitness.Chip.GB10
end
