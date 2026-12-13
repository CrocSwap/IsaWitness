/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- The scalar floating-point effect tree changes only FPSR before a
potential terminal arithmetic exception. Its exception producer can
therefore be carried in a register predicate closed under FPSR writes. -/
def FpExceptionEdges (scope : Regs → Prop) : Prop :=
  (∀ r value, scope r → scope {r with FPSR := value}) ∧
  (∀ (except : FPExc) (fpcr : BitVec 64) (s : State), ReadyBtiStep.ExecutionConfig s.regs →
    scope s.regs → NoME (FPProcessException except fpcr) s ∧ NoSee
        (FPProcessException except fpcr s))

theorem fpExceptionEdges_iff (scope : Regs → Prop) :
    FpExceptionEdges scope ↔
      (∀ r value, scope r → scope {r with FPSR := value}) ∧
      (∀ (except : FPExc) (fpcr : BitVec 64) (s : State), ReadyBtiStep.ExecutionConfig s.regs →
        scope s.regs → NoME (FPProcessException except fpcr) s ∧ NoSee
            (FPProcessException except fpcr s)) :=
  Iff.rfl

variable {P : Regs → Prop}

namespace Effects

def RaisesNoSee {α : Type} : Effects α → Prop
  | .pure _ => True
  | .alternate next | .query _ next => ∀ v, RaisesNoSee (next v)
  | .ufc next | .tinyRound _ next | .bump _ next | .fpException _ _ next => RaisesNoSee next
  | .choose _ _ _ _ next => ∀ v, RaisesNoSee (next v)
  | .raise error => IsSEE error = false

theorem raisesNoSee_bind {α β : Type} (m : Effects α) (k : α → Effects β)
    (first : RaisesNoSee m) (rest : ∀ v, RaisesNoSee (k v)) :
    RaisesNoSee (m >>= k) := by
  change RaisesNoSee (IsaWitness.Std.Forms.ScalarFP.Effects.bind m k)
  induction m with
  | pure v => exact rest v
  | alternate next ih | query _ next ih | choose _ _ _ _ next ih => exact fun v => ih v (first v)
  | ufc next ih | tinyRound _ next ih | bump _ next ih | fpException _ _ next ih => exact ih first
  | raise e => exact first

theorem sail_noME {α : Type} (m : Effects α) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (edges : FpExceptionEdges P) (scope : P s.regs) (raises : RaisesNoSee m) :
    NoME m.sail s ∧ NoSee (m.sail s) := by
  have stable := ((fpExceptionEdges_iff P).1 edges).1
  induction m generalizing s with
  | pure v => exact ⟨noME_of_ok rfl, trivial⟩
  | alternate next ih =>
    have h := IsaWitness.Std.Forms.ScalarFP.Effects.alternateModel_run s cfg
    have outcome : (Effects.alternate next).sail s = (next (featureAt s.regs .FEAT_AFP)).sail s :=
      by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, h]
    exact outcomes_of_eq outcome (ih _ s cfg scope (raises _))
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by
      show ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState plan.2 s).regs
      rwa [BtiStep.bumpsState_regs]
    have outcome : (Effects.query control next).sail s = (next plan.1).sail t := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
        control.model_run s cfg, plan, t]
    have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
    exact outcomes_of_eq outcome (ih plan.1 t cfgT (same ▸ scope) (raises _))
  | ufc next ih =>
    let t := {s with regs := setUfc s.regs}
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
    have outcome : (Effects.ufc next).sail s = next.sail t := rfl
    exact outcomes_of_eq outcome (ih t cfgT (stable _ _ scope) raises)
  | tinyRound flag next ih =>
    cases flag
    · exact outcomes_of_eq
        (by simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
                       tinyRoundModel_run false s cfg, Bool.false_eq_true, ↓reduceIte])
        (ih s cfg scope raises)
    · let t := {s with regs := setUfc s.regs}
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
        ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
      have outcome : (Effects.tinyRound true next).sail s = next.sail t := by
        simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
          tinyRoundModel_run true s cfg, ↓reduceIte, t]
      exact outcomes_of_eq outcome (ih t cfgT (stable _ _ scope) raises)
  | bump site next ih =>
    exact outcomes_of_eq
        (by simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
                       occLabel_run])
      (ih (bumpState site s) cfg scope raises)
  | choose site generator h recorded next ih =>
    obtain ⟨v, out⟩ := h (nextLabel site s) (bumpState site s)
    exact outcomes_of_eq
        (by simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
                       occLabel_run, out])
      (ih v (bumpState site s) cfg scope (raises v))
  | fpException except fpcr next ih =>
    exact sailBind_noME_noSee _ _ _ (((fpExceptionEdges_iff P).1 edges).2 except fpcr s cfg scope)
      (fun v t h => by
        cases v
        have regs := fpProcessException_success_regs except fpcr s t cfg h
        exact ih t (processException_config except fpcr s t cfg h) (regs ▸ stable _ _ scope) raises)
  | raise error => exact ⟨noME_iff.2 (fun e t h => by cases h; exact ⟨_, rfl⟩), raises⟩

theorem lower_noME {α : Type} (m : Effects α) (k : α → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (edges : FpExceptionEdges P)
    (scope : P s.regs) (raises : RaisesNoSee m)
    (rest : ∀ v t, m.sail s = .ok v t → NoME (k v).run t ∧ NoSee ((k v).run t)) :
    NoME (m.lower k).run s ∧ NoSee ((m.lower k).run s) :=
  outcomes_of_eq (IsaWitness.Std.Forms.ScalarFP.Effects.lower_run m k s cfg)
    (sailBind_noME_noSee m.sail (fun v => (k v).run) s (sail_noME m s cfg edges scope raises) rest)

end Effects



namespace Effects
theorem raisesNoSee_pure {α : Type} (a : α) : RaisesNoSee (pure a : Effects α) := True.intro

theorem raisesNoSee_map {α β : Type} (f : α → β) (m : Effects α) (checked : RaisesNoSee m) :
    RaisesNoSee (f <$> m) := raisesNoSee_bind m (fun a => pure (f a)) checked (fun _ => True.intro)

theorem raisesNoSee_refine {α : Type} {P : α → Prop} (m : Effects α)
    (returns : m.Returns P) (checked : RaisesNoSee m) :
    RaisesNoSee (m.refineResult returns) := by
  induction m with
  | pure a => exact True.intro
  | alternate next ih | query _ next ih | choose _ _ _ _ next ih =>
    exact fun v => ih v (returns v) (checked v)
  | ufc next ih | tinyRound _ next ih | bump _ next ih | fpException _ _ next ih =>
    exact ih returns checked
  | raise e => exact checked

end Effects

open Effects (RaisesNoSee raisesNoSee_pure raisesNoSee_bind raisesNoSee_map raisesNoSee_refine)

local macro "fp_raise_step" : tactic => `(tactic|
  first
    | assumption
    | exact raisesNoSee_pure _
    | exact True.intro
    | apply raisesNoSee_map
    | apply raisesNoSee_bind
    | apply raisesNoSee_refine
    | (intro)
    | (split)
    | dsimp (config := { failIfUnchanged := true }) only
    | simp (config := { failIfUnchanged := true }) only
        [RaisesNoSee, Bind.bind, Functor.map, Pure.pure,
        IsaWitness.Std.Forms.ScalarFP.Effects.signal,
        IsaWitness.Std.Forms.ScalarFP.Effects.alternateFP,
        IsaWitness.Std.Forms.ScalarFP.Effects.markTinyRound,
        IsaWitness.Std.Forms.ScalarFP.Effects.markUnderflow,
        IsaWitness.Std.Forms.ScalarFP.Effects.ask,
        IsaWitness.Std.Forms.ScalarFP.Effects.sample])

local macro "fp_raises" : tactic => `(tactic| iterate 125 (try fp_raise_step))

variable {real : Type} [SailReal real]

private theorem unpackBits_raises (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except bfloat : Bool) :
    RaisesNoSee (unpackBits (real := real) fmt op ctrl except bfloat) := by
  unfold unpackBits
  fp_raises

theorem unpackBase_raises (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except : Bool) :
    RaisesNoSee (unpackBase (real := real) fmt op ctrl except) := by
  unfold unpackBase
  iterate 60 (try first | exact unpackBits_raises _ _ _ _ _ | fp_raise_step)

theorem unpack_raises (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    RaisesNoSee (unpack (real := real) fmt op ctrl) := by
  unfold unpack
  iterate 60 (try first | exact unpackBase_raises _ _ _ _ | fp_raise_step)

theorem unpackWithExceptions_raises (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except : Bool) :
    RaisesNoSee (unpackWithExceptions (real := real) fmt op ctrl except) := by
  unfold unpackWithExceptions
  iterate 60 (try first | exact unpackBase_raises _ _ _ _ | fp_raise_step)


private theorem vectorWrite_noME {n : Nat} (dst : Fin 32) (value : Regs → BitVec n) (s : State) :
    NoME (SimdReg.writeV dst value).run s ∧ NoSee ((SimdReg.writeV dst value).run s) := by
  obtain ⟨finish, out⟩ := vectorWriter_returns dst value s
  exact ⟨noME_of_ok out, by rw [out]; trivial⟩

private theorem formatDecode_noME (ftype : BitVec 2) (valid : Format → Prog) (invalid : Prog)
    (s : State) (accept : ∀ fmt, NoME (valid fmt).run s ∧ NoSee ((valid fmt).run s))
    (reject : NoME invalid.run s ∧ NoSee (invalid.run s)) :
    let body := match Format.select ftype with
      | none => invalid
      | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid
      | some .single => valid .single
      | some .double => valid .double
    NoME body.run s ∧ NoSee (body.run s) := by
  cases h : Format.select ftype with
  | none => exact reject
  | some fmt =>
    cases fmt
    · cases hp : featureAt s.regs .FEAT_FP16
      · exact outcomes_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            invalid.run s by simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true,
                                        ↓reduceIte]) reject
      · exact outcomes_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            (valid .half).run s by simp only [testRegs, Prog.run_test, hp,
                                              ↓reduceIte]) (accept .half)
    · exact accept .single
    · exact accept .double


theorem calculation_noME {α : Type} (fmt : Format) (dst mergeSource : Fin 32)
    (operands : Regs → α) (arith : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (edges : FpExceptionEdges P) (scope : P s.regs)
        (raises : ∀ args ctrl, RaisesNoSee (arith args ctrl)) :
    NoME (calculation fmt dst mergeSource operands arith).run s ∧
      NoSee ((calculation fmt dst mergeSource operands arith).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t passed
  have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 passed
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := regs.symm ▸ cfg
  let merge := mergePlan (fpcrAt t.regs) t.regs
  let after := BtiStep.bumpsState merge.2 t
  let seed := if merge.1 then SimdReg.readV mergeSource 128 after.regs else Zeros (n := 128)
  have cfgAfter : ReadyBtiStep.ExecutionConfig after.regs :=
    (BtiStep.bumpsState_regs _ _).symm ▸ cfgT
  let effects := arith (operands t.regs) (fpcrAt after.regs)
  have exactRun : ((Prog.peek operands fun args => .peek fpcrAt fun control =>
      accumulate fmt dst control mergeSource (arith args)).run) t =
      (effects.lower (finish fmt dst seed)).run after := by
    simp only [Prog.run_peek, accumulate, askMerging_run, merge, after, effects]
    cases h : (mergePlan (fpcrAt t.regs) t.regs).1 <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Prog.run_peek, seed, merge, after]
  apply outcomes_of_eq exactRun
  have pAfter : P after.regs := ((BtiStep.bumpsState_regs _ _).trans regs) ▸ scope
  refine Effects.lower_noME effects _ after cfgAfter edges pAfter (raises _ _) ?_
  intro value out _
  unfold finish
  exact vectorWrite_noME _ _ _

theorem formatProgram_noME (ftype : BitVec 2) (p : Format → Prog) (s : State)
    (each : ∀ fmt, NoME (p fmt).run s ∧ NoSee ((p fmt).run s)) :
    NoME (formatProgram ftype p).run s ∧ NoSee ((formatProgram ftype p).run s) :=
  formatDecode_noME ftype p (.raise (fun _ => .Error_Undefined ())) s each (undefinedProgram_noME s)

theorem sign_raises (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (operand : BitVec fmt.bits) (ctrl : BitVec 64) :
    RaisesNoSee (Sign.value real neg fmt operand ctrl) := by
  unfold Sign.value
  iterate 60 (try first | exact unpackWithExceptions_raises _ _ _ _ | fp_raise_step)

theorem denorms_raises (fmt : Format) (a b : FPType) (ctrl : BitVec 64) :
    RaisesNoSee (processDenorms fmt a b ctrl) := by
  unfold processDenorms
  fp_raises

private theorem compareResult_raises {real : Type} [SailReal real] (fmt : Format)
    (a b : FPType × BitVec 1 × real) (signalAll : Bool) (ctrl : BitVec 64) :
    RaisesNoSee (Compare.result fmt a b signalAll ctrl) := by
  unfold Compare.result
  iterate 90 (try first | exact denorms_raises _ _ _ _ | fp_raise_step)

private theorem compareValue_raises {real : Type} [SailReal real] (fmt : Format)
    (a b : BitVec fmt.bits) (signalAll : Bool) (ctrl : BitVec 64) :
    RaisesNoSee (Compare.value (real := real) fmt a b signalAll ctrl) := by
  unfold Compare.value
  iterate 90 (try first
      | exact unpack_raises _ _ _
      | exact compareResult_raises _ _ _ _ _
      | fp_raise_step)

private theorem compareFinish_noME (sample : Option Bool) (flags : BitVec 4) (s : State) :
    NoME (Compare.finish sample flags).run s ∧ NoSee ((Compare.finish sample flags).run s) := by
  have returns : ∃ t, (Compare.finish sample flags).run s = .ok () t := by
    cases sample with
    | none => exact ⟨_, rfl⟩
    | some sampled =>
      simp only [Compare.finish, Prog.run_setRegs, Option.elim, Conditional.sampleProg,
                 Prog.run_test]
      split <;> exact ⟨_, rfl⟩
  obtain ⟨t, out⟩ := returns
  exact ⟨noME_of_ok out, by rw [out]; trivial⟩

private theorem compareCalculate_noME {real : Type} [SailReal real] (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (edges : FpExceptionEdges P) (scope : P s.regs) :
    NoME (Compare.calculate (real := real) fmt n m compareZero signalAll sample).run s ∧
      NoSee ((Compare.calculate (real := real) fmt n m compareZero signalAll sample).run s) := by
  let value := Compare.value (real := real) fmt (SimdReg.readV n fmt.bits s.regs)
    (Compare.operand fmt m compareZero s.regs) signalAll (fpcrAt s.regs)
  have runEq : (Compare.calculate (real := real) fmt n m compareZero signalAll sample).run s =
      (value.lower (Compare.finish sample)).run s := by
    simp only [Compare.calculate, Prog.run_peek, value]
  exact outcomes_of_eq runEq
      (Effects.lower_noME value _ s cfg edges scope (compareValue_raises _ _ _ _ _)
    (fun flags t _ => compareFinish_noME sample flags t))

theorem compareProgram_noME {real : Type} [SailReal real] (select : Compare.Selection)
    (fmt : Format) (n m : Fin 32) (signalAll : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
        (edges : FpExceptionEdges P) (scope : P s.regs) :
    NoME (Compare.program (real := real) select fmt n m signalAll).run s ∧
      NoSee ((Compare.program (real := real) select fmt n m signalAll).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t fp
  have same := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have scopeT : P t.regs := same ▸ scope
  cases select with
  | uncond compareZero =>
    exact compareCalculate_noME (real := real) fmt n m compareZero signalAll none t cfgT edges
        scopeT
  | cond condition fallback =>
    let u := bumpState 669 t
    have bumped : bumpState 669 t = u := rfl
    cases yes : Conditional.holds condition u.regs.PSTATE
    · have eq : (Prog.bump 669 (.test (fun s => Conditional.holds condition s.regs.PSTATE)
          (Compare.calculate (real := real) fmt n m false signalAll (some true))
          (Compare.finish (some false) fallback))).run t = (Compare.finish (some
              false) fallback).run u := by
        simp only [Prog.run_bump, Prog.run_test, bumped, yes, Bool.false_eq_true, ↓reduceIte]
      exact outcomes_of_eq eq (compareFinish_noME _ _ u)
    · have eq : (Prog.bump 669 (.test (fun s => Conditional.holds condition s.regs.PSTATE)
          (Compare.calculate (real := real) fmt n m false signalAll (some true))
          (Compare.finish (some false) fallback))).run t =
          (Compare.calculate (real := real) fmt n m false signalAll (some true)).run u := by
        simp only [Prog.run_bump, Prog.run_test, bumped, yes, ↓reduceIte]
      exact outcomes_of_eq eq (compareCalculate_noME (real := real) fmt n m false signalAll
        (some true) u cfgT edges scopeT)

theorem fabs_noME {real : Type} [SailReal real] (x : Fabs.Fields) (s : State)
    (ready : UserReady Fabs.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge (bumpState 4107 {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}))
    (access : FpAccessEdge (bumpState 4107 {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fabs.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fabs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fabs.form.seeIndex s.regs}
  have source := Fabs.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fabs.encode x) s off (Fabs.body real bti x) t source
  apply formatDecode_noME x.ftype (Fabs.valid real bti · x) (Fabs.invalid bti) t
  · intro fmt
    apply outcomes_of_eq (BtiStep.run_bumps [4107] _ t)
    apply eodProgram_noME bti _ (bumpState 4107 t) rfl validTaken
    intro _
    exact calculation_noME fmt (Fabs.dst x) (Fabs.dst x) (SimdReg.readV (Fabs.src x) fmt.bits)
      (Sign.value real false fmt) _ (ReadyBtiStep.preparedConfig ready _ [4107]) access edges scope
      (fun operands ctrl => sign_raises real false fmt operands ctrl)
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fneg_noME {real : Type} [SailReal real] (x : Fneg.Fields) (s : State)
    (ready : UserReady Fneg.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge (bumpState 4109 {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}))
    (access : FpAccessEdge (bumpState 4109 {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fneg.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fneg.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fneg.form.seeIndex s.regs}
  have source := Fneg.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fneg.encode x) s off (Fneg.body real bti x) t source
  apply formatDecode_noME x.ftype (Fneg.valid real bti · x) (Fneg.invalid bti) t
  · intro fmt
    apply outcomes_of_eq (BtiStep.run_bumps [4109] _ t)
    apply eodProgram_noME bti _ (bumpState 4109 t) rfl validTaken
    intro _
    exact calculation_noME fmt (Fneg.dst x) (Fneg.dst x) (SimdReg.readV (Fneg.src x) fmt.bits)
      (Sign.value real true fmt) _ (ReadyBtiStep.preparedConfig ready _ [4109]) access edges scope
      (fun operands ctrl => sign_raises real true fmt operands ctrl)
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fcmp_noME {real : Type} [SailReal real] (x : Fcmp.Fields) (s : State)
    (ready : UserReady Fcmp.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmp.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmp.form.seeIndex s.regs}
  have source := Fcmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fcmp.encode x) s off (Fcmp.body real bti x) t source
  apply formatDecode_noME x.ftype (Fcmp.valid real bti · x) (Fcmp.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fcmp.selection x) fmt (Fcmp.srcN x) (Fcmp.srcM x)
      false t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fcmpe_noME {real : Type} [SailReal real] (x : Fcmpe.Fields) (s : State)
    (ready : UserReady Fcmpe.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcmpe.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcmpe.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcmpe.form.seeIndex s.regs}
  have source := Fcmpe.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fcmpe.encode x) s off (Fcmpe.body real bti x) t source
  apply formatDecode_noME x.ftype (Fcmpe.valid real bti · x) (Fcmpe.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fcmpe.selection x) fmt (Fcmpe.srcN x) (Fcmpe.srcM x)
      true t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fccmp_noME {real : Type} [SailReal real] (x : Fccmp.Fields) (s : State)
    (ready : UserReady Fccmp.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fccmp.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fccmp.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fccmp.form.seeIndex s.regs}
  have source := Fccmp.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fccmp.encode x) s off (Fccmp.body real bti x) t source
  apply formatDecode_noME x.ftype (Fccmp.valid real bti · x) (Fccmp.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact compareProgram_noME (real := real) (Fccmp.selection x) fmt (Fccmp.srcN x) (Fccmp.srcM x)
      false t (ReadyBtiStep.preparedConfig ready _ []) access edges scope
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)



private theorem resultBumps_raises {α : Type} (sites : List Nat) (tail : Effects α)
    (safe : RaisesNoSee tail) :
    RaisesNoSee (ToFixed.resultBumps sites tail) := by
  induction sites with
  | nil => exact safe
  | cons site sites ih => exact ih

private theorem finishing_raises (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (ctrl : BitVec 64) : RaisesNoSee (ToFixed.finishing size outcome inexact ctrl)
        :=
      by
  unfold ToFixed.finishing
  fp_raises

private theorem fromUnpacked_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (input : FPType × BitVec 1 × real)
    (ctrl : BitVec 64) : RaisesNoSee (ToFixed.fromUnpacked size fraction mode unsigned input ctrl)
        :=
      by
  unfold ToFixed.fromUnpacked
  iterate 110 (try first
      | apply resultBumps_raises
      | exact finishing_raises _ _ _ _
      | fp_raise_step)

private theorem floatToInteger_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (source : BitVec fmt.bits)
    (ctrl : BitVec 64) : RaisesNoSee
        (ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode unsigned source ctrl) :=
            by
  unfold ToFixed.floatToIntegerScaled
  iterate 120 (try first | apply resultBumps_raises | exact fromUnpacked_raises _ _ _ _ _ _ |
    exact unpackWithExceptions_raises _ _ _ _ | fp_raise_step)

theorem toIntProgram_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (dst : BitVec 5) (src : Fin 32) (unsigned : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (edges : FpExceptionEdges P) (scope : P s.regs) :
    NoME (ToInt.program (real := real) fmt size dst src unsigned).run s ∧
      NoSee ((ToInt.program (real := real) fmt size dst src unsigned).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t fp
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
    (checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp).symm ▸ cfg
  let after := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
  let u := BtiStep.bumpsState [4196,4197] after
  have uRegs : u.regs = t.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs := uRegs.symm ▸ cfgT
  let ctrl := fpcrAt t.regs
  let value := ToInt.convertAt (real := real) fmt size unsigned (SimdReg.readV src fmt.bits u.regs)
    ctrl .towardZero 0
  have eq : (Prog.peek fpcrAt fun fpcr =>
      askMerging (fun _ => fpcr) (fun _ => ToInt.transfer (real := real) fmt size dst src unsigned
        fpcr .towardZero 4196 4197 0)).run t = (value.lower (ToInt.writeback size dst)).run u := by
    simp only [Prog.run_peek, askMerging_run, ToInt.transfer, BtiStep.run_bumps, value, ctrl,
               after, u]
  have raises : RaisesNoSee value := by
    unfold value ToInt.convertAt
    cases size <;> exact floatToInteger_raises _ _ _ _ _ _ _
  have scopeU : P u.regs := (uRegs.trans
    (checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp)) ▸ scope
  exact outcomes_of_eq eq (Effects.lower_noME value _ u cfgU edges scopeU raises fun v w _ => by
    have out : ∃ final, (ToInt.writeback size dst v).run w = .ok () final := ⟨_, rfl⟩
    obtain ⟨final, actual⟩ := out
    exact ⟨noME_of_ok actual, by rw [actual]; trivial⟩)

theorem fcvtzs_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzs.Fields)
    (s : State)
    (ready : UserReady Fcvtzs.form s) (off : Debug.Off s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzs.sites {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzs.sites {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzs.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvtzs.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzs.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzs.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzs.encode x) : SailM Unit) s =
      (Fcvtzs.tail real bti x).run t := by
    rw [(Fcvtzs.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzs.form s ready)]
    have runBody := Fcvtzs.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzs.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_noME (Fcvtzs.encode x) s off _ t dispatch
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Fcvtzs.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      toIntProgram_noME (real := real) fmt (Fcvtzs.size x) x.rd (Fcvtzs.src x) false t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzs.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem fcvtzu_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvtzu.Fields)
    (s : State)
    (ready : UserReady Fcvtzu.form s) (off : Debug.Off s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Fcvtzu.sites {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Fcvtzu.sites {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvtzu.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvtzu.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Fcvtzu.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Fcvtzu.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvtzu.encode x) : SailM Unit) s =
      (Fcvtzu.tail real bti x).run t := by
    rw [(Fcvtzu.binding x).dispatch real _ s (BtiStep.ready_see Fcvtzu.form s ready)]
    have runBody := Fcvtzu.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [Fcvtzu.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_noME (Fcvtzu.encode x) s off _ t dispatch
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Fcvtzu.valid real bti · x) (ToIntForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      toIntProgram_noME (real := real) fmt (Fcvtzu.size x) x.rd (Fcvtzu.src x) true t
        (ReadyBtiStep.preparedConfig ready _ Fcvtzu.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


end IsaWitness.Std.UserView.Decode
end
