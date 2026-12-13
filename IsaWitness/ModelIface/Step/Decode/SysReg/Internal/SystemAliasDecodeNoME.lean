/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.SysReg.Defs.SystemAliasBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacHintRetry
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Model-error exclusion for the operation or exact retry selected by a system alias. -/
structure SystemAliasNoMEScope (context authConfiguration : State → Prop) : Prop where
  compatibleBranch : ∀ (x : BTI.Fields) (s : State), UserReady BTI.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s →
    let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
    TakenBtiEdge {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  hintCall : ∀ (x : Hint.Fields) (s : State), UserReady Hint.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s → ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoME (execute_aarch64_instrs_system_hints op)
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) ∧
    NoSee (execute_aarch64_instrs_system_hints op
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}))
  hintRetry : ∀ (real : Type) [SailReal real] (x : Hint.Fields) (s : State),
    UserReady Hint.form s → Debug.Off s → ThisInstrA64 s.regs → authConfiguration s →
    ∀ name, Hint.kind x.CRm x.op2 = .see name →
    NoME (ExecuteA64 (real := real) (Hint.encode x))
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs})
  msrImmediateBody : ∀ (x : MsrImmediate.Fields) (s : State), UserReady MsrImmediate.form s →
    Debug.Off s → ThisInstrA64 s.regs → context s →
    NoME (do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs} ∧
    NoSee ((do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs})
  msrImmediateRetry : ∀ (real : Type) [SailReal real] (x : MsrImmediate.Fields) (s : State),
    UserReady MsrImmediate.form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    ∀ name, MsrImmediate.routingError x = some name →
    NoME (ExecuteA64 (real := real) (MsrImmediate.encode x))
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
  authenticate : ∀ {form : Form} (s : State) (keyA : Bool) (mode : PacHint.Mode),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → authConfiguration s →
    NoME (PacHint.program keyA mode).run {s with regs := Register.SEE.set form.seeIndex s.regs}

private theorem msrImmediate_noME_of_retry {real : Type} [SailReal real]
    (x : MsrImmediate.Fields) (s : State) (ready : UserReady MsrImmediate.form s)
        (off : Debug.Off s)
    (ordinary : let t := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
      let body : SailM Unit := do __ArmCertEndOfDecode (); MsrImmediate.body x
      NoME body t ∧ NoSee (body t))
    (retry : ∀ name, MsrImmediate.routingError x = some name →
      NoME (ExecuteA64 (real := real) (MsrImmediate.encode x))
        {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}) :
    NoME (__DecodeExecute (real := real) .__A64 (MsrImmediate.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
  have dispatch := MsrImmediate.decode_eq real x s.regs._PC.toNat s ready
  cases route : MsrImmediate.routingError x with
  | none =>
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (MsrImmediate.encode x) : SailM Unit) s
        =
        (do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit) after := by
      simpa only [MsrImmediate.routedBody, route] using dispatch
    have noSee : NoSee
        ((__DecodeA64 (real := real) s.regs._PC.toNat (MsrImmediate.encode x) : SailM Unit) s) := by
      rw [raw]
      exact ordinary.2
    have actual := (decodeExecute_eq_of_noSee (MsrImmediate.encode x) s off noSee).trans raw
    exact noME_iff.2 fun err final failed => noME_iff.1 ordinary.1 err final
        (actual.symm.trans failed)
  | some alias =>
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (MsrImmediate.encode x) : SailM Unit) s
        =
        .error (.User (.Error_See alias)) after := by
      rw [dispatch, MsrImmediate.routedBody, route]
      rfl
    have actual := decodeExecute_eq_of_see (MsrImmediate.encode x) s after off alias raw
    apply noME_iff.2
    intro error final failed
    exact noME_iff.1 (retry alias route) error final (actual.symm.trans failed)

private theorem pacAliasOrdinary_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode body []) (x : F) (s : State)
        (ready : UserReady form s)
    (off : Debug.Off s) (keyA : Bool) (mode : PacHint.Mode)
    (selected : body (featureAt s.regs .FEAT_BTI) x =
      PacHint.body keyA (featureAt s.regs .FEAT_BTI) (some mode))
    (taken : TakenBtiEdge {s with regs := Register.SEE.set form.seeIndex s.regs})
    (normal : let t := {s with regs := Register.SEE.set form.seeIndex s.regs}
      NoME (PacHint.program keyA mode).run t ∧ NoSee ((PacHint.program keyA mode).run t)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  let flag := featureAt s.regs .FEAT_BTI
  have decoded : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (EodCases.eodW flag (PacHint.program keyA mode)).run after := by
    rw [dispatch flag real x _ s ready rfl, selected]
    rfl
  exact decodeProgram_noME (encode x) s off _ after decoded
    (eodProgram_noME flag _ after rfl taken (fun _ => normal))

private theorem pacInvalidSelector {link second : BitVec 1}
    (bad : PacHint.select link second = none) :
    link = 0#1 ∧ second = 1#1 := by
  rcases Forms.AddSubImm.bit1_cases link with rfl | rfl <;>
    rcases Forms.AddSubImm.bit1_cases second with rfl | rfl <;>
    simp only [PacHint.select, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] at bad
  all_goals first | contradiction | exact ⟨rfl, rfl⟩

private theorem pacRetry_noME {real : Type} [SailReal real]
    {context authConfiguration : State → Prop}
    {form : Form} (execution : SystemAliasBranchScope context authConfiguration)
    (word : BitVec 32) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (latch : ThisInstrA64 s.regs) (auth : authConfiguration s)
    (index : form.seeIndex ≤ Hint.form.seeIndex)
    (retry : (__DecodeExecute (real := real) .__A64 word : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  let after := BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
  let finish : Prog := .raise fun _ => .Error_ExceptionTaken ()
  let action := EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
  let flag := featureAt after.regs .FEAT_BTI
  have hintReady : UserReady Hint.form s := {
    el0 := ready.el0
    aarch64 := ready.aarch64
    aa64el0 := ready.aa64el0
    seeLt := by have prior := ready.seeLt; omega
    seeGe := by intro k h; change (none : Option Int) = some k at h; cases h
    noAArch32Above := ready.noAArch32Above
    implementationParameters := ready.implementationParameters
    securityEncoding := ready.securityEncoding
    census := ready.census }
  have taken : TakenBtiEdge after := execution.authBti [4018] s hintReady off latch auth
  have program : action after = (EodCases.eodW flag finish).run after :=
    EodCases.eod_bind flag (EndOfInstruction ()) finish after rfl ready.aarch64 ready.aa64el0 rfl
  have normal : NoME finish.run after ∧ NoSee (finish.run after) := by
    refine ⟨noME_iff.2 ?_, rfl⟩
    intro err final failed
    cases failed
    exact ⟨_, rfl⟩
  have result :=
    (outcomes_of_eq program (eodProgram_noME flag finish after rfl taken (fun _ => normal))).1
  exact noME_iff.2 fun error final failed => noME_iff.1 result error final (retry.symm.trans failed)

@[expose] def systemAliasNoMEBranchForms {context authConfiguration : State → Prop}
    (execution : SystemAliasBranchScope context authConfiguration) : List (BranchDecodeForm context)
        :=
      [
  scopedBranchForm BTI.form BTI.encode (fun _ _ => True)
    (fun real _ x s ready step latch cfg _ => bti_btt (real := real) x s ready step step.off
      (execution.compatibleBranch x s ready step latch cfg)),
  scopedBranchForm Hint.form Hint.encode (fun _ s => authConfiguration s)
    (fun real _ x s ready step latch cfg _ => hint_btt (real := real) x s ready step step.off
      (execution.bti [4018] s ready step.off latch cfg)
          (execution.hintCall x s ready step latch cfg)),
  scopedBranchForm MsrImmediate.form MsrImmediate.encode (fun _ _ => True)
    (fun real _ x s ready step latch cfg _ => msrImmediate_btt (real := real) x s ready step step.off
      (fun _ => execution.msrImmediateBody x s ready step latch cfg)),
  scopedBranchForm Autia.form Autia.encode (fun _ s => authConfiguration s)
    (fun real _ x s ready step latch _ auth => autia_btt (real := real) x s ready step step.off
      (execution.authBti [] s ready step.off latch auth)
      (fun mode _ => execution.authenticate s true mode ready step.off latch auth)),
  scopedBranchForm Autib.form Autib.encode (fun _ s => authConfiguration s)
    (fun real _ x s ready step latch _ auth => autib_btt (real := real) x s ready step step.off
      (execution.authBti [] s ready step.off latch auth)
      (fun mode _ => execution.authenticate s false mode ready step.off latch auth))
]

theorem systemAliasNoMEForms_noModelError {context authConfiguration : State → Prop}
    (execution : SystemAliasBranchScope context authConfiguration)
    (clean : SystemAliasNoMEScope context authConfiguration) :
    ∀ row ∈ systemAliasNoMEBranchForms execution, row.NoModelError := by
  unfold systemAliasNoMEBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg _
    exact bti_noME (real := real) x s ready off (clean.compatibleBranch x s ready off latch cfg)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg auth
    exact hint_noME (real := real) x s ready off (execution.bti [4018] s ready off latch cfg)
      (clean.hintCall x s ready off latch cfg) (clean.hintRetry real x s ready off latch auth)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg _
    exact msrImmediate_noME_of_retry (real := real) x s ready off
      (clean.msrImmediateBody x s ready off latch cfg)
          (clean.msrImmediateRetry real x s ready off latch cfg)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch _ auth
    cases mode : PacHint.select x.link x.second with
    | none =>
      obtain ⟨link, second⟩ := pacInvalidSelector mode
      rcases x with ⟨l, b⟩
      dsimp at link second
      subst l
      subst b
      exact pacRetry_noME (form := Autia.form) execution (Autia.encode ⟨0#1, 1#1⟩) s ready off latch
          auth
        (by decide) (autiaAlias_exact s ready off)
    | some selected =>
      refine pacAliasOrdinary_noME Autia.decode_eq x s ready off true selected ?_
        (execution.authBti [] s ready off latch auth)
        ⟨clean.authenticate s true selected ready off latch auth,
          execution.authenticate s true selected ready off latch auth⟩
      simp only [Autia.body, mode]) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch _ auth
    cases mode : PacHint.select x.link x.second with
    | none =>
      obtain ⟨link, second⟩ := pacInvalidSelector mode
      rcases x with ⟨l, b⟩
      dsimp at link second
      subst l
      subst b
      exact pacRetry_noME (form := Autib.form) execution (Autib.encode ⟨0#1, 1#1⟩) s ready off latch
          auth
        (by decide) (autibAlias_exact s ready off)
    | some selected =>
      refine pacAliasOrdinary_noME Autib.decode_eq x s ready off false selected ?_
        (execution.authBti [] s ready off latch auth)
        ⟨clean.authenticate s false selected ready off latch auth,
          execution.authenticate s false selected ready off latch auth⟩
      simp only [Autib.body, mode]) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
