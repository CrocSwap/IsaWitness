/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.PacAuthKeyLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry
public import IsaWitness.Chip.GB10.PacVheWalk
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Chip.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem pacExecute_outcomes (keyA : Bool) (mode : PacHint.Mode) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) (feat : featureAt s.regs .FEAT_PAuth = true)
    (auth : let p := PacHint.target mode s.regs
            let m := PacHint.modifier mode s.regs
            let action := if keyA then AuthIA p m false else AuthIB p m false
            ∃ final, (∃ value, action s = .ok value final) ∨
              action s = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, PacHint.execute keyA mode s = .ok () final ∨
      PacHint.execute keyA mode s = .error (.User (.Error_ExceptionTaken ())) final := by
  rw [PacHint.execute_run keyA mode s el0]
  obtain ⟨final, normal | taken⟩ := auth
  · obtain ⟨value, ran⟩ := normal
    cases keyA <;>
      simp only [PacHint.program, Prog.run_test, feat, ↓reduceIte, PacHint.enabled,
        Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
        Bool.false_eq_true, ↓reduceIte] at ran ⊢ <;>
      rw [ran] <;> exact ⟨_, Or.inl rfl⟩
  · cases keyA <;>
      simp only [PacHint.program, Prog.run_test, feat, ↓reduceIte, PacHint.enabled,
        Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
        Bool.false_eq_true, ↓reduceIte] at taken ⊢ <;>
      rw [taken] <;> exact ⟨_, Or.inr rfl⟩

private theorem ordinaryPacHint_outcomes {F real : Type} [SailReal real] {form : Form}
    (encode : F → BitVec 32) (x : F) (s : State) (keyA : Bool) (mode : PacHint.Mode)
    (ready : UserReady form s) (off : Debug.Off s) (latch : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => PacHint.execute keyA mode)
        {s with regs := Register.SEE.set form.seeIndex s.regs})
    (source : let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
              ∃ final, PacHint.execute keyA mode after = .ok () final ∨
                PacHint.execute keyA mode after = .error (.User (.Error_ExceptionTaken ())) final) :
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  change ∃ final, PacHint.execute keyA mode after = .ok () final ∨
    PacHint.execute keyA mode after = .error (.User (.Error_ExceptionTaken ())) final at source
  obtain ⟨final, normal | taken⟩ := source
  all_goals
    have checked : NoME (PacHint.execute keyA mode) after ∧
        NoSee (PacHint.execute keyA mode after) ∧ AvoidsSErrorAt (PacHint.execute keyA mode) after := by
      first
      | exact ⟨noME_of_ok normal, by rw [normal]; trivial, avoidsSErrorOfOk normal⟩
      | refine ⟨noME_iff.2 ?_, by rw [taken]; rfl, ?_⟩
        · intro e t failed
          rw [taken] at failed
          cases failed
          exact ⟨_, rfl⟩
        · intro e t failed
          rw [taken] at failed
          cases failed
    have bti := (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [] s ready off latch matched)
    refine ⟨noME_a64_bti_at (body := fun _ => PacHint.execute keyA mode) (sites := [])
      x s ready off dispatch ⟨checked.1, checked.2.1⟩ bti, ?_⟩
    intro btt
    exact noSError_a64_bti_at (body := fun _ => PacHint.execute keyA mode) (sites := [])
      x s ready off btt dispatch (fun _ => ⟨checked.2.2, checked.2.1⟩)
private theorem hintReady {f : Form} {s : State}
    (ready : UserReady f s) (index : f.seeIndex ≤ Hint.form.seeIndex) : UserReady Hint.form s where
  el0 := ready.el0
  aarch64 := ready.aarch64
  aa64el0 := ready.aa64el0
  seeLt := by have prior := ready.seeLt; omega
  seeGe := by intro k h; change (none : Option Int) = some k at h; cases h
  noAArch32Above := ready.noAArch32Above
  implementationParameters := ready.implementationParameters
  securityEncoding := ready.securityEncoding
  census := ready.census

private theorem hintEnd_outcomes (s : State) (ready : UserReady Hint.form s)
    (off : Debug.Off s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let after := BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
    let action := EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
    NoME action after ∧ (BttNotReset s.regs → AvoidsSErrorAt action after) := by
  let after := BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
  let action := EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
  have regs : after.regs = Register.SEE.set Hint.form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    constructor <;> rw [regs] <;> assumption
  have finish : EndOfInstruction () after = .error (.User (.Error_ExceptionTaken ())) after := rfl
  change NoME action after ∧ (BttNotReset s.regs → AvoidsSErrorAt action after)
  cases bti : featureAt after.regs .FEAT_BTI with
  | false =>
    have ran : action after = .error (.User (.Error_ExceptionTaken ())) after := by
      simp only [action, EStateM.bind, eod_off after bti, finish]
    refine ⟨noME_iff.2 ?_, ?_⟩
    · intro err final failed
      rw [ran] at failed
      cases failed
      exact ⟨_, rfl⟩
    · intro _ iesb final failed
      rw [ran] at failed
      cases failed
  | true =>
    have eod := eod_on_btc after bti user.aarch64 user.aa64el0
    have step := btc_run after bti user.aarch64 user.aa64el0
    cases fault : btiFault after with
    | false =>
      have ran : action after = .error (.User (.Error_ExceptionTaken ())) after := by
        simp only [action, EStateM.bind, eod, step, fault, Bool.false_eq_true, ↓reduceIte, finish]
      refine ⟨noME_iff.2 ?_, ?_⟩
      · intro err final failed
        rw [ran] at failed
        cases failed
        exact ⟨_, rfl⟩
      · intro _ iesb final failed
        rw [ran] at failed
        cases failed
    | true =>
      have same : action after = EStateM.bind (AArch64_BranchTargetException (pcBits after))
          (fun _ => EndOfInstruction ()) after := by
        simp only [action, EStateM.bind, eod, step, fault, ↓reduceIte, bteAt_run]
      obtain ⟨err, final, path, _⟩ :=
        (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [4018] s ready off encoding matched) bti fault
      have ran : action after = .error (.User err) final := by
        rw [same]
        simp only [EStateM.bind, path]
      refine ⟨noME_iff.2 ?_, ?_⟩
      · intro err' final' failed
        rw [ran] at failed
        cases failed
        exact ⟨_, rfl⟩
      · intro btt iesb final' failed
        have nonReset : BttNotReset after.regs := by rw [regs]; exact btt
        have safe := branchTargetException_noSError (pcBits after) after user nonReset
        rw [ran] at failed
        cases failed
        exact safe iesb final path


private theorem pacHintNone {link second : BitVec 1}
    (bad : PacHint.select link second = none) : link = 0#1 ∧ second = 1#1 := by
  rcases Forms.AddSubImm.bit1_cases link with rfl | rfl <;>
    rcases Forms.AddSubImm.bit1_cases second with rfl | rfl <;>
    simp only [PacHint.select, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] at bad
  all_goals first | contradiction | exact ⟨rfl, rfl⟩

private theorem ordinaryDispatch {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : Bool → F → Prog}
    (decodeEq : EodCases.DecodeEq form encode body [])
    (x : F) (s : State) (ready : UserReady form s) (keyA : Bool) (mode : PacHint.Mode)
    (selected : body (featureAt s.regs .FEAT_BTI) x = PacHint.body keyA (featureAt s.regs .FEAT_BTI) (some mode)) :
    (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => PacHint.execute keyA mode)
        {s with regs := Register.SEE.set form.seeIndex s.regs} := by
  rw [decodeEq (featureAt s.regs .FEAT_BTI) real x _ s ready rfl]
  rw [selected]
  exact PacHint.body_run keyA (featureAt s.regs .FEAT_BTI) (some mode) _ rfl
    (ReadyBtiStep.preparedConfig ready form.seeIndex [])

private theorem aliasPacHint_outcomes {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (ready : UserReady form s)
    (off : Debug.Off s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (index : form.seeIndex ≤ Hint.form.seeIndex)
    (dispatch : (__DecodeExecute (real := real) .__A64 word : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs})) :
    let action := (__DecodeExecute (real := real) .__A64 word : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  have checked := hintEnd_outcomes s (hintReady ready index) off latch matched
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro error final failed
    exact noME_iff.1 checked.1 error final (dispatch.symm.trans failed)
  · intro btt iesb final failed
    exact checked.2 btt iesb final (dispatch.symm.trans failed)


private theorem pacHint_selectedOutcomes {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : Bool → F → Prog}
    (decodeEq : EodCases.DecodeEq form encode body [])
    (x : F) (s : State) (keyA : Bool) (mode : PacHint.Mode)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs)
    (selected : body (featureAt s.regs .FEAT_BTI) x = PacHint.body keyA (featureAt s.regs .FEAT_BTI) (some mode)) :
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have chip : MatchesChipCensus gb10 after.regs := by
    obtain ⟨core, m, imp, pa, pmu, debug, zero⟩ := shape.hardware
    exact ⟨core, m, imp, pa, pmu, debug, zero⟩
  have afterShape : VheWitnessShape after :=
    ⟨chip, shape.hcr, shape.tcr, shape.sctlr, shape.mair, shape.scr⟩
  have auth := gb10_authKey_vhe_outcome keyA (PacHint.target mode after.regs)
    (PacHint.modifier mode after.regs) after user (show haltedAt s.regs = false from haltedAt_of_off off)
    (catchQuiet_of_off s s off (same_refl' s))
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) afterShape t1sz ns
  have feat : featureAt after.regs .FEAT_PAuth = true :=
    featureAt_of_commonFeature (matchesChip_of_full afterShape.hardware.full)
      (show gb10.commonFeature .FEAT_PAuth = some true from by decide)
  exact ordinaryPacHint_outcomes encode x s keyA mode ready off encoding shape.hardware.full
    (ordinaryDispatch decodeEq x s ready keyA mode selected)
    (pacExecute_outcomes keyA mode after user.el0 feat auth)


/-- Cover the ordinary AUTIA paths and the exact invalid-selector HINT retry. -/
theorem gb10_autia_decodeOutcomes {real : Type} [SailReal real] (x : Autia.Fields) (s : State)
    (ready : UserReady Autia.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Autia.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  cases selected : PacHint.select x.link x.second with
  | none =>
    obtain ⟨link, second⟩ := pacHintNone selected
    rcases x with ⟨l, b⟩
    dsimp at link second
    subst l
    subst b
    exact aliasPacHint_outcomes (Autia.encode ⟨0#1, 1#1⟩) s ready off encoding shape.hardware.full
      (by decide) (autiaAlias_exact s ready off)
  | some mode =>
    refine pacHint_selectedOutcomes Autia.decode_eq x s true mode ready off encoding shape t1sz ns ?_
    simp only [Autia.body, selected]


/-- Cover the ordinary AUTIB paths and the exact invalid-selector HINT retry. -/
theorem gb10_autib_decodeOutcomes {real : Type} [SailReal real] (x : Autib.Fields) (s : State)
    (ready : UserReady Autib.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Autib.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  cases selected : PacHint.select x.link x.second with
  | none =>
    obtain ⟨link, second⟩ := pacHintNone selected
    rcases x with ⟨l, b⟩
    dsimp at link second
    subst l
    subst b
    exact aliasPacHint_outcomes (Autib.encode ⟨0#1, 1#1⟩) s ready off encoding shape.hardware.full
      (by decide) (autibAlias_exact s ready off)
  | some mode =>
    refine pacHint_selectedOutcomes Autib.decode_eq x s false mode ready off encoding shape t1sz ns ?_
    simp only [Autib.body, selected]

end IsaWitness.Chip.GB10
end
