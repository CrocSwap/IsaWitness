/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpRoundingNoME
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs

import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

open Effects (RaisesNoSee raisesNoSee_bind raisesNoSee_map raisesNoSee_refine)
variable {P : Regs → Prop}

private theorem defaultNaN_raises (fmt : Format) (ctrl : BitVec 64) :
    RaisesNoSee (defaultNaN fmt ctrl) := fun _ => True.intro

private theorem valueRaises_ite {α : Type} (condition : Prop) [Decidable condition]
    (yes no : Effects α) (thenSafe : RaisesNoSee yes) (elseSafe : RaisesNoSee no) :
    RaisesNoSee (if condition then yes else no) := by
  by_cases h : condition
  · simpa only [h, ↓reduceIte] using thenSafe
  · simpa only [h, ↓reduceIte] using elseSafe

private theorem valueRaises_dite {α : Type} (condition : Prop) [Decidable condition]
    (yes : condition → Effects α) (no : ¬ condition → Effects α)
    (thenSafe : ∀ h, RaisesNoSee (yes h)) (elseSafe : ∀ h, RaisesNoSee (no h)) :
    RaisesNoSee (if h : condition then yes h else no h) := by
  by_cases h : condition
  · simpa only [h, ↓reduceDIte] using thenSafe h
  · simpa only [h, ↓reduceDIte] using elseSafe h

open Lean Elab Tactic Meta in
local elab "fp_value_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    let binder := t.bindingDomain!
    if binder.isAppOf ``Prod then
      evalTactic (← `(tactic| intro pair; rcases pair with ⟨left, right⟩))
    else
      evalTactic (← `(tactic| intro))
    return
  if t.isConstOf ``True then
    evalTactic (← `(tactic| exact True.intro))
    return
  unless t.isAppOf ``RaisesNoSee do throwError "unexpected arithmetic effect obligation"
  let e := t.appArg!.consumeMData.headBeta
  let focused (new : Expr) : TacticM Unit := do
    replaceMainGoal [← g.replaceTargetDefEq (t.appFn!.app new)]
  match e with
  | .letE _ _ value body _ => focused (body.instantiate1 value); return
  | .fvar id =>
    let decl ← id.getDecl
    if let some value := decl.value? then
      focused value
      return
  | _ => pure ()
  match e.getAppFn with
  | .const head _ =>
    if head == ``Bind.bind || head == ``IsaWitness.Std.Forms.ScalarFP.Effects.bind then
      evalTactic (← `(tactic| apply raisesNoSee_bind))
    else if head == ``Functor.map then
      evalTactic (← `(tactic| apply raisesNoSee_map))
    else if head == ``Pure.pure || head == ``IsaWitness.Std.Forms.ScalarFP.Effects.pure then
      evalTactic (← `(tactic| exact True.intro))
    else if head == ``IsaWitness.Std.Forms.ScalarFP.Effects.refineResult then
      evalTactic (← `(tactic| apply raisesNoSee_refine))
    else if head == ``ite then evalTactic (← `(tactic| apply valueRaises_ite))
    else if head == ``dite then evalTactic (← `(tactic| apply valueRaises_dite))
    else if head.toString.contains ".match_" then evalTactic (← `(tactic| split))
    else if head == ``round then evalTactic (← `(tactic| exact round_raises _ _ _ _ _ _))
    else if head == ``unpack then evalTactic (← `(tactic| exact unpack_raises _ _ _))
    else if head == ``unpackWithExceptions then evalTactic
        (← `(tactic| exact unpackWithExceptions_raises _ _ _ _))
    else if head == ``defaultNaN then evalTactic (← `(tactic| exact defaultNaN_raises _ _))
    else if head == ``processDenorms then evalTactic (← `(tactic| exact denorms_raises _ _ _ _))
    else
      evalTactic (← `(tactic| (
        simp (config := {failIfUnchanged := true}) only [RaisesNoSee,
          IsaWitness.Std.Forms.ScalarFP.Effects.signal,
          IsaWitness.Std.Forms.ScalarFP.Effects.alternateFP,
          IsaWitness.Std.Forms.ScalarFP.Effects.markTinyRound,
          IsaWitness.Std.Forms.ScalarFP.Effects.markUnderflow,
          IsaWitness.Std.Forms.ScalarFP.Effects.ask,
          IsaWitness.Std.Forms.ScalarFP.Effects.sample])))
  | .lam .. => focused e
  | _ => throwError "arithmetic effect head needs an explicit rule"
private theorem processNaN_raises (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64)
    (fpexc : Bool) (kind : FPType) (valid : IsNaN kind) :
    RaisesNoSee (processNaN fmt op ctrl fpexc kind valid) := by
  unfold processNaN
  iterate 70 (try first | exact defaultNaN_raises _ _ | fp_value_step)

private theorem processNaNs_raises (fmt : Format) (a b : FPType)
    (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    RaisesNoSee (processNaNs fmt a b op1 op2 ctrl fpexc) := by
  unfold processNaNs
  iterate 140 (try first | exact processNaN_raises _ _ _ _ _ _ | fp_value_step)

private theorem processNaNs3_raises (fmt : Format) (a b c : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    RaisesNoSee (processNaNs3 fmt a b c op1 op2 op3 ctrl fpexc) := by
  unfold processNaNs3
  iterate 160 (try first | exact processNaN_raises _ _ _ _ _ _ | fp_value_step)

private theorem processDenorms3_raises (fmt : Format) (a b c : FPType) (ctrl : BitVec 64) :
    RaisesNoSee (processDenorms3 fmt a b c ctrl) := by
  unfold processDenorms3
  repeat' fp_value_step

theorem fpAdd_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    RaisesNoSee (fpAdd (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpAdd fpAddPrefix fpAddBody
  repeat' first
    | exact processNaNs_raises _ _ _ _ _ _ _
    | exact processNaNs3_raises _ _ _ _ _ _ _ _ _
    | exact processDenorms3_raises _ _ _ _ _
    | fp_value_step

theorem fpSub_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    RaisesNoSee (fpSub (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpSub fpSubPrefix fpSubBody
  repeat' first
    | exact processNaNs_raises _ _ _ _ _ _ _
    | exact processNaNs3_raises _ _ _ _ _ _ _ _ _
    | exact processDenorms3_raises _ _ _ _ _
    | fp_value_step

theorem fpMul_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) :
    RaisesNoSee (fpMul (real := real) fmt op1 op2 ctrl) := by
  unfold fpMul fpMulPrefix fpMulBody
  repeat' first
    | exact processNaNs_raises _ _ _ _ _ _ _
    | exact processNaNs3_raises _ _ _ _ _ _ _ _ _
    | exact processDenorms3_raises _ _ _ _ _
    | fp_value_step

theorem fpDiv_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) :
    RaisesNoSee (fpDiv (real := real) fmt op1 op2 ctrl) := by
  unfold fpDiv fpDivPrefix fpDivBody
  repeat' first
    | exact processNaNs_raises _ _ _ _ _ _ _
    | exact processNaNs3_raises _ _ _ _ _ _ _ _ _
    | exact processDenorms3_raises _ _ _ _ _
    | fp_value_step

theorem fpMulAdd_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (addend op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    RaisesNoSee (fpMulAdd (real := real) fmt addend op1 op2 ctrl fpexc) := by
  unfold fpMulAdd fpMulAddPrefix fpMulAddBody
  repeat' first
    | exact processNaNs_raises _ _ _ _ _ _ _
    | exact processNaNs3_raises _ _ _ _ _ _ _ _ _
    | exact processDenorms3_raises _ _ _ _ _
    | fp_value_step

theorem fadd_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fadd.Fields) (s : State)
    (ready : UserReady Fadd.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fadd.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fadd.encode x)) s := by
  apply noME_a64_bti_at x s ready off (Fadd.decode_eq real x s.regs._PC.toNat s ready) _
    ((takenBtiEdge_iff _).1 taken)
  let t : State := {s with regs := Register.SEE.set Fadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply outcomes_of_eq (Fadd.program_run real x t cfg)
  unfold Fadd.program
  apply formatProgram_noME x.ftype _ t
  intro fmt
  exact calculation_noME fmt (Fadd.dst x) (Fadd.srcN x)
    (binaryOperands fmt (Fadd.srcN x) (Fadd.srcM x))
    (fun args ctrl => fpAdd (real := real) fmt args.1 args.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpAdd_raises fmt args.1 args.2 ctrl true)


theorem fsub_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fsub.Fields) (s : State)
    (ready : UserReady Fsub.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fsub.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fsub.encode x)) s := by
  apply noME_a64_bti_at x s ready off (Fsub.decode_eq real x s.regs._PC.toNat s ready) _
    ((takenBtiEdge_iff _).1 taken)
  let t : State := {s with regs := Register.SEE.set Fsub.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply outcomes_of_eq (Fsub.program_run real x t cfg)
  unfold Fsub.program
  apply formatProgram_noME x.ftype _ t
  intro fmt
  exact calculation_noME fmt (Fsub.dst x) (Fsub.srcN x)
    (binaryOperands fmt (Fsub.srcN x) (Fsub.srcM x))
    (fun args ctrl => fpSub (real := real) fmt args.1 args.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpSub_raises fmt args.1 args.2 ctrl true)


theorem fmul_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fmul.Fields) (s : State)
    (ready : UserReady Fmul.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fmul.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmul.encode x)) s := by
  apply noME_a64_bti_at x s ready off (Fmul.decode_eq real x s.regs._PC.toNat s ready) _
    ((takenBtiEdge_iff _).1 taken)
  let t : State := {s with regs := Register.SEE.set Fmul.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply outcomes_of_eq (Fmul.program_run real x t cfg)
  unfold Fmul.program
  apply formatProgram_noME x.ftype _ t
  intro fmt
  exact calculation_noME fmt (Fmul.dst x) (Fmul.srcN x)
    (binaryOperands fmt (Fmul.srcN x) (Fmul.srcM x))
    (fun args ctrl => fpMul (real := real) fmt args.1 args.2 ctrl)
    t cfg access edges scope (fun args ctrl => fpMul_raises fmt args.1 args.2 ctrl)


theorem fdiv_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fdiv.Fields) (s : State)
    (ready : UserReady Fdiv.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fdiv.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fdiv.encode x)) s := by
  apply noME_a64_bti_at x s ready off (Fdiv.decode_eq real x s.regs._PC.toNat s ready) _
    ((takenBtiEdge_iff _).1 taken)
  let t : State := {s with regs := Register.SEE.set Fdiv.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply outcomes_of_eq (Fdiv.program_run real x t cfg)
  unfold Fdiv.program
  apply formatProgram_noME x.ftype _ t
  intro fmt
  exact calculation_noME fmt (Fdiv.dst x) (Fdiv.srcN x)
    (binaryOperands fmt (Fdiv.srcN x) (Fdiv.srcM x))
    (fun args ctrl => fpDiv (real := real) fmt args.1 args.2 ctrl)
    t cfg access edges scope (fun args ctrl => fpDiv_raises fmt args.1 args.2 ctrl)


theorem fmadd_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fmadd.Fields) (s : State)
    (ready : UserReady Fmadd.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fmadd.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmadd.encode x)) s := by
  apply noME_a64_bti_at x s ready off (Fmadd.decode_eq real x s.regs._PC.toNat s ready) _
    ((takenBtiEdge_iff _).1 taken)
  let t : State := {s with regs := Register.SEE.set Fmadd.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  apply outcomes_of_eq (Fmadd.program_run real x t cfg)
  unfold Fmadd.program
  apply formatProgram_noME x.ftype _ t
  intro fmt
  exact calculation_noME fmt (Fmadd.dst x) (Fmadd.srcA x)
    (fusedOperands fmt (Fmadd.srcA x) (Fmadd.srcN x) (Fmadd.srcM x))
    (fun args ctrl => fpMulAdd (real := real) fmt args.1 args.2.1 args.2.2 ctrl true)
    t cfg access edges scope (fun args ctrl => fpMulAdd_raises fmt args.1 args.2.1 args.2.2 ctrl
                              true)



private theorem convertNaN_raises (src dst : Format) (x : BitVec src.bits) :
    RaisesNoSee (Precision.convertNaN src dst x) := True.intro

private theorem unpackCV_raises {real : Type} [SailReal real] (src : Format)
    (x : BitVec src.bits) (ctrl : BitVec 64) :
    RaisesNoSee (Precision.unpackCV (real := real) src x ctrl) := by
  unfold Precision.unpackCV
  repeat' first | exact unpackBase_raises _ _ _ _ | fp_value_step

private theorem afterUnpack_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) (mode : Precision.Mode) :
    ∀ input, RaisesNoSee (Precision.afterUnpack (real := real) src dst op ctrl mode input) := by
  intro input
  unfold Precision.afterUnpack
  repeat' first | exact convertNaN_raises _ _ _ | fp_value_step

theorem precisionConvert_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) :
    RaisesNoSee (Precision.convert (real := real) src dst op ctrl) := by
  unfold Precision.convert Precision.convertWithMode Precision.convertBody
  repeat' first | exact unpackCV_raises _ _ _ | exact afterUnpack_raises _ _ _ _ _ _ | fp_value_step

theorem fcvt_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Fcvt.Fields) (s : State)
    (ready : UserReady Fcvt.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs})
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Fcvt.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcvt.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcvt.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Fcvt.encode x) : SailM Unit) s =
      (Fcvt.tail real bti x).run t := by
    rw [(Fcvt.binding x).dispatch real _ s (BtiStep.ready_see Fcvt.form s ready)]
    have body := Fcvt.decode_run real bti x t rfl cfg
    rw [Fcvt.body, Case.ofLawful_prog] at body
    exact body
  apply decodeProgram_noME (Fcvt.encode x) s off _ t dispatch
  cases formats : Fcvt.formats x with
  | none =>
    simp only [Fcvt.tail, formats]
    exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)
  | some pair =>
    rcases pair with ⟨src, dst⟩
    simp only [Fcvt.tail, formats]
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact calculation_noME dst (Fcvt.dst x) (Fcvt.dst x) (SimdReg.readV (Fcvt.src x) src.bits)
      (Precision.convert (real := real) src dst) t cfg access edges scope
          (precisionConvert_raises src dst)

private theorem intToFloatAt_raises {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (unsigned : Bool) (value : BitVec size.bits)
    (ctrl : BitVec 64) (fraction : Convert.Fraction size) :
    RaisesNoSee (Convert.integerToFloatAt (real := real) fmt size unsigned value ctrl fraction) :=
        by
  unfold Convert.integerToFloatAt
  repeat' fp_value_step

private theorem convertWriteback_noME (fmt : Format) (dst : Fin 32) (merge : Bool)
    (seed : BitVec 128)
    (value : BitVec fmt.bits) (s : State) :
    NoME (Convert.writeback fmt dst merge seed value).run s ∧ NoSee
        ((Convert.writeback fmt dst merge seed value).run s) :=
      by
  cases merge
  · simp only [Convert.writeback, Bool.false_eq_true, ↓reduceIte]
    exact vectorWrite_noME _ _ _
  · simp only [Convert.writeback, ↓reduceIte, finish]
    exact vectorWrite_noME _ _ _

theorem convertProgram_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (dst : Fin 32) (src : BitVec 5) (unsigned : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s)
    (edges : FpExceptionEdges P) (scope : P s.regs) :
    NoME (Convert.program (real := real) fmt size dst src unsigned).run s ∧
      NoSee ((Convert.program (real := real) fmt size dst src unsigned).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t fp
  have same := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp
  let plan := mergePlan (fpcrAt t.regs) t.regs
  let after := BtiStep.bumpsState plan.2 t
  let u := BtiStep.bumpsState [4196,4197] after
  have uRegs : u.regs = s.regs :=
    (BtiStep.bumpsState_regs _ _).trans ((BtiStep.bumpsState_regs _ _).trans same)
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs := uRegs.symm ▸ cfg
  let ctrl := fpcrAt t.regs
  let seed := Convert.seedAt dst plan.1 u.regs
  let value := Convert.integerToFloatAt (real := real) fmt size unsigned
    (Convert.readInt size src u.regs) ctrl (Convert.zeroFraction size)
  have eq : (Prog.peek fpcrAt fun fpcr =>
      askMerging (fun _ => fpcr)
          (fun merge => Convert.transfer (real := real) fmt size dst src unsigned
        merge fpcr 4196 4197 (Convert.zeroFraction size))).run t =
        (value.lower (Convert.writeback fmt dst plan.1 seed)).run u := by
    simp only [Prog.run_peek, askMerging_run, Convert.transfer, BtiStep.run_bumps, value, ctrl,
               after, u, plan, seed]
  exact outcomes_of_eq eq (Effects.lower_noME value _ u cfgU edges (uRegs ▸ scope)
    (intToFloatAt_raises _ _ _ _ _ _) (fun v w _ => convertWriteback_noME fmt dst plan.1 seed v w))


theorem scvtf_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Scvtf.Fields) (s : State)
    (ready : UserReady Scvtf.form s) (off : Debug.Off s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Scvtf.sites {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Scvtf.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Scvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Scvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Scvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Scvtf.encode x) : SailM Unit) s =
      (Scvtf.tail real bti x).run t := by
    rw [(Scvtf.binding x).dispatch real _ s (BtiStep.ready_see Scvtf.form s ready)]
    have runBody := Scvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Scvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_noME (Scvtf.encode x) s off _ t dispatch
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Scvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      convertProgram_noME (real := real) fmt (Scvtf.size x) (Scvtf.dst x) x.rn false t
        (ReadyBtiStep.preparedConfig ready _ Scvtf.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)


theorem ucvtf_noME {real : Type} [SailReal real] [SailReal.Laws real] (x : Ucvtf.Fields) (s : State)
    (ready : UserReady Ucvtf.form s) (off : Debug.Off s)
    (access : FpAccessEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState Ucvtf.sites {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}))
    (edges : FpExceptionEdges P) (scope : P (Register.SEE.set Ucvtf.form.seeIndex s.regs)) :
    NoME (__DecodeExecute (real := real) .__A64 (Ucvtf.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set Ucvtf.form.seeIndex s.regs}
  let t := BtiStep.bumpsState Ucvtf.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Ucvtf.encode x) : SailM Unit) s =
      (Ucvtf.tail real bti x).run t := by
    rw [(Ucvtf.binding x).dispatch real _ s (BtiStep.ready_see Ucvtf.form s ready)]
    have runBody := Ucvtf.decode_run real bti x decoded rfl (ReadyBtiStep.preparedConfig ready _ [])
    rw [Ucvtf.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_noME (Ucvtf.encode x) s off _ t dispatch
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have scopeT : P t.regs := (BtiStep.bumpsState_regs _ _).symm ▸ scope
  apply formatDecode_noME x.ftype (Ucvtf.valid real bti · x) (ConvertForms.invalid bti) t
  · intro fmt
    exact eodProgram_noME bti _ t enabled taken (fun _ =>
      convertProgram_noME (real := real) fmt (Ucvtf.size x) (Ucvtf.dst x) x.rn true t
        (ReadyBtiStep.preparedConfig ready _ Ucvtf.sites) access edges scopeT)
  · exact eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)



end IsaWitness.Std.UserView.Decode
end
