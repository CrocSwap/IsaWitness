/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Std.UserView.Decode.Forms.Internal.FpAccessFromEntry
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 10000

private theorem routedEntry_taken (target : BitVec 2) (record : ExceptionRecord) (s before : State)
    (same : Drive.Same s before) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true)
    (kind : EntryLivenessKind record.exceptype) (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) final := by
  have notZero : target ≠ EL0 := by rcases levels with eq | eq | eq <;> rw [eq] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : Regime.haveEL s.regs target = true := by
    rcases levels with eq | eq | eq <;> rw [eq] <;>
      simp [Regime.haveEL, EL0, EL1, EL2, EL3, has2, has3]
  have guards := exceptionEntry_ctx_of_available s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target notZero available enabled
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have latch : ThisInstrA64 before.regs := same.1 ▸ encoding
  exact takeException_el0_taken target record s.regs._PC 0 before guards beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched)
    (EntryLivenessRecord.intro kind (fun _ => latch.not_t16) noPa)

private theorem el2At_eq (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    el2At s.regs = (el2Enabled s).1 :=
  (EStateM.Result.ok.inj ((el2Query_run s cfg.noAArch32Above cfg.aa64el0).symm.trans
    (el2Enabled_run s))).1

private theorem target_supported (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (guard : Bool) :
    let level := if el2At s.regs && guard then EL2 else EL1
    (level = EL1 ∨ level = EL2 ∨ level = EL3) ∧ (level = EL2 → (el2Enabled s).1 = true) := by
  cases enabled : el2At s.regs <;> cases guard <;>
    simp [enabled, ← el2At_eq s cfg, EL1, EL2, EL3]

theorem gb10_softwareBreakpoint_taken (immediate : BitVec 16) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_SoftwareBreakpoint immediate s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, exactRoute⟩ :=
    softwareBreakpoint_handoff immediate s cfg
  have route := target_supported s cfg (hcrTge s.regs ||
      (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs) == 1#1))
  obtain ⟨final, terminal⟩ := routedEntry_taken _ record s before same user halted quiet encoding matched
    route.1 route.2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨final, exactRoute.trans terminal⟩

theorem gb10_fpTrappedException_taken (isAse : Bool) (accumulated : BitVec 8) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_FPTrappedException isAse accumulated s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, exactRoute⟩ :=
    fpTrappedException_handoff isAse accumulated s cfg
  have route := target_supported s cfg (hcrTge s.regs)
  obtain ⟨final, terminal⟩ := routedEntry_taken _ record s before same user halted quiet encoding matched
    route.1 route.2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨final, exactRoute.trans terminal⟩


theorem gb10_fpAccessTrap_taken (requested : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (possible : requested = EL1 ∨ (requested = EL2 ∧ el2At s.regs = true) ∨
      (requested = EL3 ∧ hasEL3 s.regs = true)) :
    ∃ final, AArch64_AdvSIMDFPAccessTrap requested s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, actual, kind, _, noPa, rfl⟩, same, exactRoute⟩ :=
    fpAccessTrap_handoff requested s cfg
  rcases kind with ⟨rfl, enabled, kind⟩ | ⟨rfl, kind⟩
  · obtain ⟨final, terminal⟩ := routedEntry_taken EL2 record s before same user halted quiet encoding matched
      (.inr (.inl rfl)) (fun _ => (el2At_eq s cfg).symm ▸ enabled)
      ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact ⟨final, exactRoute.trans terminal⟩
  · have target : actual = EL1 ∨ actual = EL2 ∨ actual = EL3 := by
      rcases possible with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have enabled (isEL2 : actual = EL2) : (el2Enabled s).1 = true := by
      subst actual
      rcases possible with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact (el2At_eq s cfg).symm ▸ h
      · exact absurd h (by decide)
    obtain ⟨final, terminal⟩ := routedEntry_taken _ record s before same user halted quiet encoding matched
      target enabled ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact ⟨final, exactRoute.trans terminal⟩



theorem gb10_fpAccessEdge (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    FpAccessEdge s := by
  apply fpAccessEdge_of_sourceTraps s cfg
  intro el t same possible
  have route : el = EL1 ∨ (el = EL2 ∧ el2At t.regs = true) ∨ (el = EL3 ∧ hasEL3 t.regs = true) := by
    rwa [same.1]
  have quietAfter : CatchQuiet t := by unfold CatchQuiet at *; rwa [same.1]
  exact gb10_fpAccessTrap_taken el t (same.1 ▸ cfg) (userCtx_congr user same.1)
    (same.1 ▸ halted) quietAfter (same.1 ▸ encoding) (same.1 ▸ matched) route

theorem gb10_advSimdAccessEdge (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    AdvSimdAccessEdge s := by
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  exact advSimdAccessEdge_of_fpAccess s cfg (gb10_fpAccessEdge s cfg user halted quiet encoding matched)
    (by simp only [streaming, noSme, Bool.false_and])




theorem gb10_fpAccessEdge_atPrefix {form : Form} (sites : List Nat) (s : State)
    (ready : UserReady form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    FpAccessEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    constructor <;> rw [regs]
    all_goals assumption
  have quiet := catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩
  apply gb10_fpAccessEdge after (ReadyBtiStep.preparedConfig ready _ _) user
  · rw [regs]
    exact haltedAt_of_off debug
  · unfold CatchQuiet at *
    rw [regs]
    exact quiet
  · rw [regs, thisInstrA64_iff]
    exact (thisInstrA64_iff (r := s.regs)).1 encoding
  · rw [regs]
    exact matched

theorem gb10_advSimdAccessEdge_atPrefix {form : Form} (sites : List Nat) (s : State)
    (ready : UserReady form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    AdvSimdAccessEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  exact advSimdAccessEdge_of_fpAccess after (ReadyBtiStep.preparedConfig ready _ _)
    (gb10_fpAccessEdge_atPrefix sites s ready debug encoding matched)
    (by simp only [streaming, regs, show featureAt (Register.SEE.set form.seeIndex s.regs) .FEAT_SME =
      featureAt s.regs .FEAT_SME from rfl, noSme, Bool.false_and])



theorem gb10_fpProcessException_noME (except : FPExc) (ctrl : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (FPProcessException except ctrl) s ∧ NoSee (FPProcessException except ctrl s) := by
  rcases fpProcessException_handoff_or_sticky except ctrl s cfg with normal | path
  · obtain ⟨t, actual, _⟩ := normal
    exact ⟨noME_of_ok actual, by rw [actual]; trivial⟩
  · obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, actual⟩ := path
    have supported := target_supported s cfg (hcrTge s.regs)
    obtain ⟨final, terminal⟩ := routedEntry_taken _ record s before same user halted quiet encoding matched
      supported.1 supported.2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    have exactOutcome := actual.trans terminal
    refine ⟨noME_iff.2 ?_, by rw [exactOutcome]; rfl⟩
    intro e t failed
    rw [exactOutcome] at failed
    cases failed
    exact ⟨_, rfl⟩


end IsaWitness.Chip.GB10
end
