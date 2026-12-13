/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpMoveNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpMoveNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Branch-state preservation through scalar FP calculation, move and exception effects. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

private theorem fpProcessException_controls (except : FPExc) (ctrl : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (start : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (FPProcessException except ctrl s) := by
  rcases fpProcessException_handoff_or_sticky except ctrl s cfg with normal | entered
  · obtain ⟨t, actual, regs, _⟩ := normal
    rw [actual]
    change AtEL0 t ∧ t.regs.PSTATE.nRW = 0#1
    unfold AtEL0 at *
    rw [regs]
    exact ⟨start, a64⟩
  · obtain ⟨_, before, ⟨record, _, _, _, rfl⟩, same, actual⟩ := entered
    rw [actual]
    have prior : AtEL0 before := by
      unfold AtEL0 at *
      rw [same.1]
      exact start
    exact ka_takeException _ record _ _ before prior (same.1.symm ▸ a64)

private theorem Effects.sail_controls {α : Type} (m : Effects α) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (start : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (m.sail s) := by
  induction m generalizing s with
  | pure v => exact ⟨start, a64⟩
  | alternate next ih =>
    have h := IsaWitness.Std.Forms.ScalarFP.Effects.alternateModel_run s cfg
    have outcome : (Effects.alternate next).sail s = (next (featureAt s.regs .FEAT_AFP)).sail s :=
      by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, h]
    rw [outcome]
    exact ih _ s cfg start a64
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
    have outcome : (Effects.query control next).sail s = (next plan.1).sail t := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
        control.model_run s cfg, plan, t]
    rw [outcome]
    exact ih plan.1 t (same.symm ▸ cfg) ⟨same.symm ▸ start.1, same.symm ▸ start.2⟩ (same.symm ▸ a64)
  | ufc next ih =>
    let t := {s with regs := setUfc s.regs}
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
    have outcome : (Effects.ufc next).sail s = next.sail t := rfl
    rw [outcome]
    exact ih t cfgT ⟨start.1, start.2⟩ a64
  | tinyRound flag next ih =>
    cases flag
    · have outcome : (Effects.tinyRound false next).sail s = next.sail s := by
        simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
          tinyRoundModel_run false s cfg, Bool.false_eq_true, ↓reduceIte]
      rw [outcome]
      exact ih s cfg start a64
    · let t := {s with regs := setUfc s.regs}
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
        ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
      have outcome : (Effects.tinyRound true next).sail s = next.sail t := by
        simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
          tinyRoundModel_run true s cfg, ↓reduceIte, t]
      rw [outcome]
      exact ih t cfgT ⟨start.1, start.2⟩ a64
  | bump site next ih =>
    have outcome : (Effects.bump site next).sail s = next.sail (bumpState site s) := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, occLabel_run]
    rw [outcome]
    exact ih _ cfg start a64
  | choose site generator h recorded next ih =>
    obtain ⟨v, out⟩ := h (nextLabel site s) (bumpState site s)
    have outcome : (Effects.choose site generator h recorded next).sail s =
        (next v).sail (bumpState site s) := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
                 occLabel_run, out]
    rw [outcome]
    exact ih v _ cfg start a64
  | fpException except fpcr next ih =>
    change A64EL0OK (EStateM.bind (FPProcessException except fpcr) (fun _ => next.sail) s)
    have kept := fpProcessException_controls except fpcr s cfg start a64
    cases ran : FPProcessException except fpcr s with
    | ok v t =>
      rw [ran] at kept
      simp only [EStateM.bind, ran]
      exact ih t (processException_config except fpcr s t cfg (by cases v; exact ran)) kept.1 kept.2
    | error e t =>
      rw [ran] at kept
      simp only [EStateM.bind, ran]
      cases e <;> exact kept
  | raise error => exact ⟨Or.inl start.1, start.2⟩

private theorem Effects.lower_controls {α : Type} (m : Effects α) (k : α → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (start : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1)
    (rest : ∀ v t, m.sail s = .ok v t → AtEL0 t → t.regs.PSTATE.nRW = 0#1 → A64EL0OK ((k v).run t))
        :
    A64EL0OK ((m.lower k).run s) := by
  rw [IsaWitness.Std.Forms.ScalarFP.Effects.lower_run m k s cfg]
  have preserved := Effects.sail_controls m s cfg start a64
  change A64EL0OK (EStateM.bind m.sail (fun v => (k v).run) s)
  cases out : m.sail s with
  | ok v t =>
    rw [out] at preserved
    simpa only [EStateM.bind, out] using rest v t out preserved.1 preserved.2
  | error e t =>
    rw [out] at preserved
    cases e <;> simpa only [EStateM.bind, out, A64EL0OK] using preserved



private theorem decodeProgram_btt {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (off : Debug.Off s) (p : Prog) (t : State)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s = p.run t)
    (checked : A64EL0OK (p.run t) ∧ NoSee (p.run t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  have clean : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat word s) :=
    dispatch.symm ▸ checked.2
  have same := (decodeExecute_eq_of_noSee word s off clean).trans dispatch
  exact keepsBtt_of_a64EL0OK (same.symm ▸ checked.1)

private theorem controls_of_eq {α : Type} {a b : EStateM.Result (Sail.Error exception) State α}
    (same : a = b) (checked : A64EL0OK b ∧ NoSee b) : A64EL0OK a ∧ NoSee a :=
  same.symm ▸ checked

private theorem undefinedProgram_check (s : State) (h0 : AtEL0 s) :
    A64EL0OK ((Prog.raise (fun _ => .Error_Undefined ())).run s) ∧
      NoSee ((Prog.raise (fun _ => .Error_Undefined ())).run s) :=
  ⟨⟨Or.inl h0.1, h0.2⟩, (undefinedProgram_noME s).2⟩

private theorem eodProgram_controls (bti : Bool) (p : Prog) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (taken : TakenBtiEdge s)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1)
    (ordinary : bti = false ∨ btiFault s = false → A64EL0OK (p.run s) ∧ NoSee (p.run s)) :
    A64EL0OK ((EodCases.eodW bti p).run s) ∧ NoSee ((EodCases.eodW bti p).run s) := by
  cases bti
  · exact ordinary (.inl rfl)
  · cases fault : btiFault s
    · have result : (EodCases.eodW true p).run s = p.run s := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, Bool.false_eq_true]
      exact controls_of_eq result (ordinary (.inr fault))
    · obtain ⟨error, finish, out, notSee⟩ := (takenBtiEdge_iff s).1 taken hb fault
      have exactOutcome : (EodCases.eodW true p).run s = .error (.User error) finish := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, EodCases.bteCall,
          Prog.run_call, Call.run, Exc.run, out]
      have kept := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits s) s h0 hn
      rw [out] at kept
      exact controls_of_eq exactOutcome ⟨kept, notSee⟩

private theorem fpCheckProgram_controls (p : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : FpAccessEdge s) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1)
    (ordinary : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → AtEL0 t → t.regs.PSTATE.nRW = 0#1 →
      A64EL0OK (p.run t) ∧ NoSee (p.run t)) :
    A64EL0OK ((checkFpen p).run s) ∧ NoSee ((checkFpen p).run s) := by
  have eq := checkFpen_run p s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  apply controls_of_eq eq.symm
  have first := KAAuto.ArmFull.Functions.AArch64_CheckFPEnabled () s h0 hn
  have clean := ((fpAccessEdge_iff s).1 access).2
  cases took : AArch64_CheckFPEnabled () s with
  | ok v t =>
    cases v
    rw [took] at first
    simpa only [EStateM.bind, took] using ordinary t took first.1 first.2
  | error error t =>
    rw [took] at first clean
    simpa only [EStateM.bind, took] using And.intro first clean

private theorem vectorWrite_controls {n : Nat} (dst : Fin 32) (value : Regs → BitVec n)
    (s : State) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((SimdReg.writeV dst value).run s) ∧ NoSee ((SimdReg.writeV dst value).run s) :=
  ⟨writeV_a64EL0 dst value s h0 hn, by
    obtain ⟨_, ran⟩ := vectorWriter_returns dst value s
    rw [ran]
    trivial⟩

private theorem formatDecode_controls (ftype : BitVec 2) (valid : Format → Prog) (invalid : Prog)
    (s : State) (accept : ∀ fmt, A64EL0OK ((valid fmt).run s) ∧ NoSee ((valid fmt).run s))
    (reject : A64EL0OK (invalid.run s) ∧ NoSee (invalid.run s)) :
    let body := match Format.select ftype with
      | none => invalid
      | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid
      | some .single => valid .single
      | some .double => valid .double
    A64EL0OK (body.run s) ∧ NoSee (body.run s) := by
  cases Format.select ftype with
  | none => exact reject
  | some fmt =>
    cases fmt
    · cases hp : featureAt s.regs .FEAT_FP16
      · exact controls_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            invalid.run s by simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true,
                                        ↓reduceIte]) reject
      · exact controls_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            (valid .half).run s by simp only [testRegs, Prog.run_test, hp,
                                              ↓reduceIte]) (accept .half)
    · exact accept .single
    · exact accept .double

variable {P : Regs → Prop}

private theorem calculation_controls {α : Type} (fmt : Format) (dst mergeSource : Fin 32)
    (operands : Regs → α) (arith : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (edges : FpExceptionEdges P) (scope : P s.regs)
        (raises : ∀ args ctrl, Effects.RaisesNoSee (arith args ctrl))
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((calculation fmt dst mergeSource operands arith).run s) ∧
      NoSee ((calculation fmt dst mergeSource operands arith).run s) := by
  refine ⟨?_,
          (calculation_noME fmt dst mergeSource operands arith s cfg access edges scope raises).2⟩
  have ran := checkFpen_run
    (Prog.peek operands fun args => .peek fpcrAt fun control => accumulate fmt dst control
     mergeSource (arith args))
    s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have sameRun : (calculation fmt dst mergeSource operands arith).run s = _ := ran.symm
  rw [sameRun]
  have started := KAAuto.ArmFull.Functions.AArch64_CheckFPEnabled () s h0 hn
  cases checked : AArch64_CheckFPEnabled () s with
  | error e t =>
    rw [checked] at started
    simpa only [EStateM.bind, checked] using started
  | ok x t =>
    cases x
    rw [checked] at started
    simp only [EStateM.bind, checked]
    have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := regs.symm ▸ cfg
    let merge := mergePlan (fpcrAt t.regs) t.regs
    let after := BtiStep.bumpsState merge.2 t
    let seed := if merge.1 then SimdReg.readV mergeSource 128 after.regs else Zeros (n := 128)
    have stable : after.regs = t.regs := BtiStep.bumpsState_regs _ _
    have cfgAfter : ReadyBtiStep.ExecutionConfig after.regs := stable.symm ▸ cfgT
    let effects := arith (operands t.regs) (fpcrAt after.regs)
    have exactRun : ((Prog.peek operands fun args => .peek fpcrAt fun control =>
        accumulate fmt dst control mergeSource (arith args)).run) t =
        (effects.lower (finish fmt dst seed)).run after := by
      simp only [Prog.run_peek, accumulate, askMerging_run, merge, after, effects]
      cases h : (mergePlan (fpcrAt t.regs) t.regs).1 <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, Prog.run_peek, seed, merge, after]
    rw [exactRun]
    refine Effects.lower_controls effects _ after cfgAfter
      ⟨stable.symm ▸ started.1.1, stable.symm ▸ started.1.2⟩ (stable.symm ▸ started.2) ?_
    intro value u _ hu n
    unfold finish
    exact writeV_a64EL0 _ _ u hu n



private theorem formatProgram_controls (ftype : BitVec 2) (p : Format → Prog) (s : State)
    (h0 : AtEL0 s)
    (each : ∀ fmt, A64EL0OK ((p fmt).run s) ∧ NoSee ((p fmt).run s)) :
    A64EL0OK ((formatProgram ftype p).run s) ∧ NoSee ((formatProgram ftype p).run s) :=
  formatDecode_controls ftype p (.raise (fun _ => .Error_Undefined ())) s each
      (undefinedProgram_check s h0)

private theorem fpMove_controls (fmt : Format) (dst : Fin 32) (source : Move.Source)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((Move.program fmt dst source).run s) ∧ NoSee ((Move.program fmt dst source).run s) :=
      by
  apply fpCheckProgram_controls _ s cfg access h0 hn
  intro t _ stable a64
  have regs := BtiStep.bumpsState_regs (Move.sites source) t
  exact controls_of_eq (BtiStep.run_bumps _ _ _) (vectorWrite_controls dst _ _
    ⟨regs.symm ▸ stable.1, regs.symm ▸ stable.2⟩ (regs.symm ▸ a64))

private theorem fmovCheck_controls (fmt : Format) (dst src : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((Fmov.move fmt dst src).run s) ∧ NoSee ((Fmov.move fmt dst src).run s) := by
  apply fpCheckProgram_controls _ s cfg access h0 hn
  intro t _ stable a64
  have exactTail := Prog.run_peek (SimdReg.readV src fmt.bits) (finish fmt dst 0) t
  apply controls_of_eq exactTail
  unfold finish
  exact vectorWrite_controls _ _ _ stable a64

theorem fabs_btt {real : Type} [SailReal real] (x : Fabs.Fields) (s : State)
    (ready : UserReady Fabs.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge
     (bumpState 4107 {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}))
    (access : FpAccessEdge
     (bumpState 4107 {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fabs.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fabs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}
  have source := Fabs.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_btt (Fabs.encode x) s step.off (Fabs.body real bti x) t source
  apply formatDecode_controls x.ftype (Fabs.valid real bti · x) (Fabs.invalid bti) t
  · intro fmt
    apply controls_of_eq (BtiStep.run_bumps [4107] _ t)
    apply eodProgram_controls bti _ (bumpState 4107 t) rfl validTaken ⟨step.user.el0, step.btt⟩
        step.user.aarch64
    intro _
    exact calculation_controls fmt (Fabs.dst x) (Fabs.dst x) (SimdReg.readV (Fabs.src x) fmt.bits)
      (Sign.value real false fmt) _ (ReadyBtiStep.preparedConfig ready _ [4107]) access edges scope
      (fun operands ctrl => sign_raises real false fmt operands ctrl) ⟨step.user.el0, step.btt⟩
          step.user.aarch64
  · exact eodProgram_controls bti _ t rfl taken ⟨step.user.el0,
                                                 step.btt⟩ step.user.aarch64
                                                 (fun _ => undefinedProgram_check t
                                                  ⟨step.user.el0, step.btt⟩)


theorem fneg_btt {real : Type} [SailReal real] (x : Fneg.Fields) (s : State)
    (ready : UserReady Fneg.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge
     (bumpState 4109 {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}))
    (access : FpAccessEdge
     (bumpState 4109 {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fneg.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fneg.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}
  have source := Fneg.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_btt (Fneg.encode x) s step.off (Fneg.body real bti x) t source
  apply formatDecode_controls x.ftype (Fneg.valid real bti · x) (Fneg.invalid bti) t
  · intro fmt
    apply controls_of_eq (BtiStep.run_bumps [4109] _ t)
    apply eodProgram_controls bti _ (bumpState 4109 t) rfl validTaken ⟨step.user.el0, step.btt⟩
        step.user.aarch64
    intro _
    exact calculation_controls fmt (Fneg.dst x) (Fneg.dst x) (SimdReg.readV (Fneg.src x) fmt.bits)
      (Sign.value real true fmt) _ (ReadyBtiStep.preparedConfig ready _ [4109]) access edges scope
      (fun operands ctrl => sign_raises real true fmt operands ctrl) ⟨step.user.el0, step.btt⟩
          step.user.aarch64
  · exact eodProgram_controls bti _ t rfl taken ⟨step.user.el0,
                                                 step.btt⟩ step.user.aarch64
                                                 (fun _ => undefinedProgram_check t
                                                  ⟨step.user.el0, step.btt⟩)


theorem fadd_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fadd.Fields) (s : State)
    (ready : UserReady Fadd.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fadd.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fadd.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Fadd.decode_eq real x s.regs._PC.toNat s ready) taken
      ?_
  let t : State := {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply controls_of_eq (Fadd.program_run real x t cfg)
  unfold Fadd.program
  apply formatProgram_controls x.ftype _ t ⟨step.user.el0, step.btt⟩
  intro fmt
  exact calculation_controls fmt (Fadd.dst x) (Fadd.srcN x)
    (binaryOperands fmt (Fadd.srcN x) (Fadd.srcM x))
    (fun args ctrl => fpAdd (real := real) fmt args.1 args.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpAdd_raises fmt args.1 args.2 ctrl true)
        ⟨step.user.el0, step.btt⟩ step.user.aarch64


theorem fsub_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fsub.Fields) (s : State)
    (ready : UserReady Fsub.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fsub.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fsub.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Fsub.decode_eq real x s.regs._PC.toNat s ready) taken
      ?_
  let t : State := {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply controls_of_eq (Fsub.program_run real x t cfg)
  unfold Fsub.program
  apply formatProgram_controls x.ftype _ t ⟨step.user.el0, step.btt⟩
  intro fmt
  exact calculation_controls fmt (Fsub.dst x) (Fsub.srcN x)
    (binaryOperands fmt (Fsub.srcN x) (Fsub.srcM x))
    (fun args ctrl => fpSub (real := real) fmt args.1 args.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpSub_raises fmt args.1 args.2 ctrl true)
        ⟨step.user.el0, step.btt⟩ step.user.aarch64


theorem fmul_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fmul.Fields) (s : State)
    (ready : UserReady Fmul.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fmul.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fmul.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Fmul.decode_eq real x s.regs._PC.toNat s ready) taken
      ?_
  let t : State := {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply controls_of_eq (Fmul.program_run real x t cfg)
  unfold Fmul.program
  apply formatProgram_controls x.ftype _ t ⟨step.user.el0, step.btt⟩
  intro fmt
  exact calculation_controls fmt (Fmul.dst x) (Fmul.srcN x)
    (binaryOperands fmt (Fmul.srcN x) (Fmul.srcM x))
    (fun args ctrl => fpMul (real := real) fmt args.1 args.2 ctrl)
    t cfg access edges scope (fun args ctrl => fpMul_raises fmt args.1 args.2 ctrl)
        ⟨step.user.el0, step.btt⟩ step.user.aarch64


theorem fdiv_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fdiv.Fields) (s : State)
    (ready : UserReady Fdiv.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fdiv.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fdiv.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Fdiv.decode_eq real x s.regs._PC.toNat s ready) taken
      ?_
  let t : State := {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply controls_of_eq (Fdiv.program_run real x t cfg)
  unfold Fdiv.program
  apply formatProgram_controls x.ftype _ t ⟨step.user.el0, step.btt⟩
  intro fmt
  exact calculation_controls fmt (Fdiv.dst x) (Fdiv.srcN x)
    (binaryOperands fmt (Fdiv.srcN x) (Fdiv.srcM x))
    (fun args ctrl => fpDiv (real := real) fmt args.1 args.2 ctrl)
    t cfg access edges scope (fun args ctrl => fpDiv_raises fmt args.1 args.2 ctrl)
        ⟨step.user.el0, step.btt⟩ step.user.aarch64


theorem fmadd_btt {real : Type} [SailReal real] [SailReal.Laws real] (x : Fmadd.Fields) (s : State)
    (ready : UserReady Fmadd.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fmadd.form.seeIndex s.regs)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fmadd.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Fmadd.decode_eq real x s.regs._PC.toNat s ready)
      taken ?_
  let t : State := {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply controls_of_eq (Fmadd.program_run real x t cfg)
  unfold Fmadd.program
  apply formatProgram_controls x.ftype _ t ⟨step.user.el0, step.btt⟩
  intro fmt
  exact calculation_controls fmt (Fmadd.dst x) (Fmadd.srcA x)
    (fusedOperands fmt (Fmadd.srcA x) (Fmadd.srcN x) (Fmadd.srcM x))
    (fun args ctrl => fpMulAdd (real := real) fmt args.1 args.2.1 args.2.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpMulAdd_raises fmt args.1 args.2.1 args.2.2 ctrl
                              true) ⟨step.user.el0, step.btt⟩ step.user.aarch64


theorem fmov_btt {real : Type} [SailReal real] (x : Fmov.Fields) (s : State)
    (ready : UserReady Fmov.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge
     (bumpState 4108 {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs}))
    (access : FpAccessEdge
     (bumpState 4108 {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fmov.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs}
  have source := Fmov.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_btt (Fmov.encode x) s step.off (Fmov.body bti x) t source
  apply formatDecode_controls x.ftype (Fmov.valid bti · x) (Fmov.invalid bti) t
  · intro fmt
    apply controls_of_eq (BtiStep.run_bumps [4108] _ t)
    apply eodProgram_controls bti _ (bumpState 4108 t) rfl validTaken ⟨step.user.el0, step.btt⟩
        step.user.aarch64
    intro _
    exact fmovCheck_controls fmt (Fmov.dst x) (Fmov.src x) _
      (ReadyBtiStep.preparedConfig ready _ [4108]) access ⟨step.user.el0,
                                                           step.btt⟩ step.user.aarch64
  · exact eodProgram_controls bti _ t rfl taken ⟨step.user.el0,
                                                 step.btt⟩ step.user.aarch64
                                                 (fun _ => undefinedProgram_check t
                                                  ⟨step.user.el0, step.btt⟩)


theorem fcsel_btt {real : Type} [SailReal real] (x : Fcsel.Fields) (s : State)
    (ready : UserReady Fcsel.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs}) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Fcsel.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs}
  have source := Fcsel.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_btt (Fcsel.encode x) s step.off (Fcsel.body bti x) t source
  apply formatDecode_controls x.ftype (Fcsel.valid bti · x) (Fcsel.invalid bti) t
  · intro fmt
    apply eodProgram_controls bti _ t rfl taken ⟨step.user.el0, step.btt⟩ step.user.aarch64
    intro _
    exact fpMove_controls fmt (Fcsel.dst x) (Fcsel.source x) t
      (ReadyBtiStep.preparedConfig ready _ []) access ⟨step.user.el0, step.btt⟩ step.user.aarch64
  · exact eodProgram_controls bti _ t rfl taken ⟨step.user.el0,
                                                 step.btt⟩ step.user.aarch64
                                                 (fun _ => undefinedProgram_check t
                                                  ⟨step.user.el0, step.btt⟩)


theorem fmovImm_btt {real : Type} [SailReal real] (x : FmovImm.Fields) (s : State)
    (ready : UserReady FmovImm.form s) (step : StepReady s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs}) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (FmovImm.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs}
  have source := FmovImm.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_btt (FmovImm.encode x) s step.off (FmovImm.body bti x) t source
  apply formatDecode_controls x.ftype (FmovImm.valid bti · x) (FmovImm.invalid bti) t
  · intro fmt
    apply eodProgram_controls bti _ t rfl taken ⟨step.user.el0, step.btt⟩ step.user.aarch64
    intro _
    exact fpMove_controls fmt (FmovImm.dst x) (FmovImm.source x) t
      (ReadyBtiStep.preparedConfig ready _ []) access ⟨step.user.el0, step.btt⟩ step.user.aarch64
  · exact eodProgram_controls bti _ t rfl taken ⟨step.user.el0,
                                                 step.btt⟩ step.user.aarch64
                                                 (fun _ => undefinedProgram_check t
                                                  ⟨step.user.el0, step.btt⟩)



end IsaWitness.Std.UserView.Decode
end
