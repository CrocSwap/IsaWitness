/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
public import IsaWitness.Std.Kit.UserView.ExclusiveEffectsAuto
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Kit.LoadStore.Sequence
public import IsaWitness.Std.Cycle.Proof.S3FpKernelSafe
public import IsaWitness.Std.Cycle.Proof.S3MinMaxSafe
public import IsaWitness.Std.Forms.ScalarFP.ResultRefinement
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpSafeRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpNaNRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpAddSubRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMulDivRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpArithmeticRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpConvertRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpToIntRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpUnpackRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpSafeRaises
public meta import IsaWitness.Std.Kit.LiftableCheck

/-!
# S3 (c): a second stepper for `Prog.Raises seeFreeKinds`

`srk_cases` (plain) and `ssimd_rk_cases` (SIMD wrappers) step raise-kind goals like the entry-read steppers of
`S3ViewAuto`: `constructor` only on exposed program constructors, bump sites, exclusive dispatch (`rk_cu`, `rk_eod`),
lane loops (`rk_range`) and the FP exception branch (`rk_processException`).
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd

namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore

local notation "RK" => Prog.Raises IsaWitness.Std.Cycle.Proof.seeFreeKinds

private theorem undefOK : RaiseKind.of (.Error_Undefined ()) ∈ IsaWitness.Std.Cycle.Proof.seeFreeKinds := by
  simp [RaiseKind.of, IsaWitness.Std.Cycle.Proof.seeFreeKinds_eq]

public theorem rk_eod {p : Prog} (bti : Bool) (h : RK p) : RK (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

public theorem rk_cu (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, RK (k b)) :
    RK (LdstKit.ExclStoreCU.cuStep site overlap bti k) := by
  cases overlap
  · exact h false
  · refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact rk_eod bti (.raise fun _ => by
      simp [RaiseKind.of, IsaWitness.Std.Cycle.Proof.seeFreeKinds_eq])

public theorem rk_range {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, RK (k v)) → RK (step i a k)) (finish : ∀ a, RK (next a)) :
    RK (RangeTransfer.program count step accum next) :=
  RangeTransfer.program_property (fun p => RK p) count step accum next each finish

public theorem rk_processException (except : FPExc) (fpcr : BitVec 64) {k : Prog} (h : RK k) :
    RK (Forms.ScalarFP.processException except fpcr k) := by
  have takeR (el : BitVec 2) (rec : ExceptionRecord) : RK (Forms.ScalarFP.take el rec) := .call (fun _ => .done)
  have enterR (rec : ExceptionRecord) : RK (Forms.ScalarFP.enter rec) := by
    apply raises_askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact .test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : RK (Forms.ScalarFP.trapProgram acc) :=
    .choose (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ => enterR _))))
  have signal : RK (Forms.ScalarFP.takeFP except) := .choose (fun _ => .bump (trap _))
  have sticky : RK (Forms.ScalarFP.setFlag except k) := .setRegs h
  apply Prog.Raises.bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (raises_askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

/-! ## FP effect trees without raises -/

/-- Every `raise` in the FP effect tree has an allowed kind. -/
public def EffRF {α : Type} : Forms.ScalarFP.Effects α → Prop
  | .pure _ => True
  | .alternate next => ∀ b, EffRF (next b)
  | .query _ next => ∀ b, EffRF (next b)
  | .ufc next => EffRF next
  | .tinyRound _ next => EffRF next
  | .bump _ next => EffRF next
  | .choose _ _ _ _ next => ∀ a, EffRF (next a)
  | .fpException _ _ next => EffRF next
  | .raise e => RaiseKind.of e ∈ seeFreeKinds

namespace EffRF
variable {α : Type}
public theorem pure (a : α) : EffRF (.pure a : Forms.ScalarFP.Effects α) := trivial
public theorem alternate {next : Bool → Forms.ScalarFP.Effects α} (h : ∀ b, EffRF (next b)) :
    EffRF (.alternate next) := h
public theorem query {c} {next : Bool → Forms.ScalarFP.Effects α} (h : ∀ b, EffRF (next b)) :
    EffRF (.query c next) := h
public theorem ufc {next : Forms.ScalarFP.Effects α} (h : EffRF next) : EffRF (.ufc next) := h
public theorem tinyRound {f} {next : Forms.ScalarFP.Effects α} (h : EffRF next) : EffRF (.tinyRound f next) := h
public theorem bump {site} {next : Forms.ScalarFP.Effects α} (h : EffRF next) : EffRF (.bump site next) := h
public theorem choose {β : Type} {site} {g : Undef β} {hp hr} {next : β → Forms.ScalarFP.Effects α}
    (h : ∀ a, EffRF (next a)) : EffRF (.choose site g hp hr next) := h
public theorem fpException {e fpcr} {next : Forms.ScalarFP.Effects α} (h : EffRF next) :
    EffRF (.fpException e fpcr next) := h
end EffRF

public theorem rf_bind {α β : Type} (m : Forms.ScalarFP.Effects α) (k : α → Forms.ScalarFP.Effects β)
    (hm : EffRF m) (hk : ∀ a, EffRF (k a)) : EffRF (m.bind k) := by
  induction m with
  | pure a => exact hk a
  | alternate next ih => exact fun b => ih b (hm b)
  | query c next ih => exact fun b => ih b (hm b)
  | ufc next ih => exact ih hm
  | tinyRound f next ih => exact ih hm
  | bump site next ih => exact ih hm
  | choose site g hp hr next ih => exact fun a => ih a (hm a)
  | fpException e fpcr next ih => exact ih hm
  | raise e => exact hm

public theorem rf_bindOp {α β : Type} (m : Forms.ScalarFP.Effects α) (k : α → Forms.ScalarFP.Effects β)
    (hm : EffRF m) (hk : ∀ a, EffRF (k a)) : EffRF (m >>= k) := rf_bind m k hm hk

public theorem rf_map {α β : Type} (f : α → β) (m : Forms.ScalarFP.Effects α) (hm : EffRF m) :
    EffRF (f <$> m) := rf_bind m (fun a => .pure (f a)) hm (fun _ => trivial)

public theorem rf_refine {α : Type} {P : α → Prop} (m : Forms.ScalarFP.Effects α) (returns : m.Returns P)
    (hm : EffRF m) : EffRF (m.refineResult returns) := by
  induction m with
  | pure a => exact trivial
  | alternate next ih => exact fun v => ih v (returns v) (hm v)
  | query _ next ih => exact fun v => ih v (returns v) (hm v)
  | choose _ _ _ _ next ih => exact fun v => ih v (returns v) (hm v)
  | ufc next ih => exact ih returns hm
  | tinyRound _ next ih => exact ih returns hm
  | bump _ next ih => exact ih returns hm
  | fpException _ _ next ih => exact ih returns hm
  | raise e => exact hm

/-- The DecodeEL0 FP safety library: every raise is `Error_Undefined`, an allowed kind. -/
public theorem effRF_of_safe {α : Type} (m : Forms.ScalarFP.Effects α)
    (h : UserView.Decode.ScalarFpSafety.SafeRaises m) : EffRF m := by
  induction m with
  | pure a => exact trivial
  | alternate next ih => exact fun v => ih v (h v)
  | query _ next ih => exact fun v => ih v (h v)
  | choose _ _ _ _ next ih => exact fun v => ih v (h v)
  | ufc next ih => exact ih h
  | tinyRound _ next ih => exact ih h
  | bump _ next ih => exact ih h
  | fpException _ _ next ih => exact ih h
  | raise e =>
    change e = .Error_Undefined () at h
    subst h; exact undefOK

/-- An FP effect tree with allowed raises, lowered onto allowed continuations raises only allowed kinds. -/
public theorem rk_lower {α : Type} (m : Forms.ScalarFP.Effects α) (k : α → Prog) (hm : EffRF m)
    (tail : ∀ a, RK (k a)) : RK (m.lower k) := by
  induction m with
  | pure a => exact tail a
  | alternate next ih => exact .peek fun b => ih b (hm b)
  | query control next ih =>
    cases control
    · exact ih false (hm false)
    · exact .peek fun b => ih b (hm b)
    · exact raises_askFullA64 fun b => ih b (hm b)
  | ufc next ih => exact .setRegs (ih hm)
  | tinyRound fpexc next ih => cases fpexc; exact ih hm; exact .setRegs (ih hm)
  | bump site next ih => exact .bump (ih hm)
  | choose site generator h recorded next ih => exact .choose fun a => ih a (hm a)
  | fpException except fpcr next ih => exact rk_processException except fpcr (ih hm)
  | raise e => exact .raise fun _ => hm

/-- Sequencing keeps the allowed raise kinds. -/
public theorem rk_thenProg {p q : Prog} (hp : RK p) (hq : RK q) : RK (p.thenProg q) := by
  induction hp with
  | done => exact hq
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek fun v => ih v
  | choose _ ih => exact .choose fun v => ih v
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call fun v => ih v
  | raise h => exact .raise h

/-! ## Tactics -/

private meta def isRK (t : Expr) : Bool := t.getAppFn.isConstOf ``Prog.Raises

private meta def rkHead : TacticM (Option Name) := do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless isRK t do return none
  return t.getAppArgs.back!.getAppFn.constName?

elab "srk_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless isRK t do throwError "srk_head: not a raise-kind goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← IsaWitness.Std.UserView.LiftableCheck.step p
  if p' == p then throwError "srk_head: already in head form"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'))]

elab "srk_ctor" : tactic => withMainContext do
  let some h ← rkHead | throwError "srk_ctor: not a raise-kind goal"
  unless (← getEnv).isConstructor h do throwError "srk_ctor: head {h} is not a program constructor"
  evalTactic (← `(tactic| constructor))

elab "srk_excl" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isRK target do throwError "not a raise-kind goal"
  let args := target.getAppArgs
  let stop := fun (h : Name) => h == ``LdstKit.ExclStoreCU.cuStep || h == ``EodCases.eodW
  let program ← IsaWitness.Std.UserView.LiftableCheck.step args.back! (stop := stop)
  let some head := program.getAppFn.constName? | throwError "program has no visible head"
  let rule ← if head == ``LdstKit.ExclStoreCU.cuStep then pure ``rk_cu
    else if head == ``EodCases.eodW then pure ``rk_eod
    else throwError "no exclusive rule for {head}"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))

/-- Apply the sequencing rule at a `thenProg` head. -/
elab "srk_then_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless isRK t do throwError "not a raise-kind goal"
  let args := t.getAppArgs
  let p := args.back!.consumeMData.headBeta
  unless p.getAppFn.isConstOf ``Prog.thenProg do throwError "not a thenProg head"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p))
  replaceMainGoal (← g'.apply (← mkConstWithFreshMVarLevels ``rk_thenProg))

/-- Close a continuation goal from a local `∀ v, RK (k v)`. -/
elab "srk_kont" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isRK tgt do throwError "not the expected goal"
  unless tgt.getAppArgs.back!.consumeMData.headBeta.getAppFn.isFVar do throwError "program head is not a local continuation"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← whnfR d.type).isForall do continue
    let ok ← observing? do
      let gs ← g.apply (mkFVar d.fvarId)
      unless gs.isEmpty do throwError "srk_kont: side goals"
    if ok.isSome then return
  throwError "srk_kont: no continuation hypothesis applies"

macro "srk_kind" : tactic =>
  `(tactic| (simp only [RaiseKind.of, IsaWitness.Std.Cycle.Proof.seeFreeKinds_eq, List.mem_cons, List.mem_singleton,
      reduceCtorEq, or_true, true_or, or_false, List.not_mem_nil]; done))

macro "srk_step" : tactic =>
  `(tactic| (first
    | srk_ctor
    | srk_kind
    | (intro _)
    | (refine raises_bumps _ ?_)
    | srk_head
    | split))

private meta def wrapperRule : Name → Option Name
  | ``SimdAccess.askEL2 => some ``raises_askEL2
  | ``SimdAccess.askHost => some ``raises_askHost
  | ``SimdAccess.askFullA64 => some ``raises_askFullA64
  | ``SimdAccess.fpTrap => some ``raises_fpTrap
  | ``SimdAccess.checkEL3 => some ``raises_checkEL3
  | ``SimdAccess.checkCptr => some ``raises_checkCptr
  | ``SimdAccess.checkFpen => some ``raises_checkFpen
  | ``SimdAccess.checkStreaming => some ``raises_checkStreaming
  | ``SimdAccess.checkAdvSimd => some ``raises_checkAdvSimd
  | ``SimdAccess.streamingTrap => some ``raises_streamingTrap
  | ``VectorEnable.askEL0Mode => some ``raises_askEL0Mode
  | ``VectorEnable.queryMode => some ``raises_queryMode
  | ``VectorEnable.askEnabled => some ``raises_askEnabled
  | ``SimdLength.lengthSetup => some ``raises_lengthSetup
  | ``Forms.ScalarFP.processException => some ``rk_processException
  | ``RangeTransfer.program => some ``rk_range
  | ``List.foldr => some ``raises_bumps
  | ``LdstKit.ExclStoreCU.cuStep => some ``rk_cu
  | ``EodCases.eodW => some ``rk_eod
  | ``Prog.thenProg => some ``rk_thenProg
  | ``Forms.ScalarFP.Effects.lower => some ``rk_lower
  | _ => none

private meta partial def expose (e : Expr) (fuel : Nat := 400) : MetaM Expr := do
  if fuel = 0 then throwError "SIMD raise head normalization exhausted its fuel"
  let e ← whnfCore e
  if let .proj name field value := e then
    let value' ← expose value (fuel - 1)
    if value' == value then return e
    else return ← expose (.proj name field value') (fuel - 1)
  if let .proj name field value := e.getAppFn then
    let value' ← expose value (fuel - 1)
    if value' == value then return e
    else return ← expose (mkAppN (.proj name field value') e.getAppArgs) (fuel - 1)
  let some head := e.getAppFn.constName? | return e
  if (wrapperRule head).isSome || IsaWitness.Std.UserView.LiftableCheck.stopHeads.contains head then return e
  if (← getEnv).isConstructor head || (← isMatcher head) then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | none => return e
  | some e' => expose e' (fuel - 1)

elab "ssimd_rk_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isRK target do throwError "not a raise-kind goal"
  let args := target.getAppArgs
  let program ← expose args.back!
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal [updated]
  if let some rule := wrapperRule head then
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if (← getEnv).isConstructor head then
    evalTactic (← `(tactic| constructor))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported SIMD program head {head}"

/-- Unfold the head definition of the effect tree in an `EffRF` goal, one step. -/
elab "srf_unfold" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.getAppFn.isConstOf ``EffRF do throwError "not an EffRF goal"
  let args := target.getAppArgs
  let m := (← whnfCore args.back!)
  let some m' ← unfoldDefinition? m | throwError "effect tree head does not unfold"
  replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push m'))]

private meta def safeRule : Name → Option Name
  | ``Forms.ScalarFP.fpAdd => some ``UserView.Decode.ScalarFpSafety.fpAdd_safe
  | ``Forms.ScalarFP.fpSub => some ``UserView.Decode.ScalarFpSafety.fpSub_safe
  | ``Forms.ScalarFP.fpMul => some ``UserView.Decode.ScalarFpSafety.fpMul_safe
  | ``Forms.ScalarFP.fpDiv => some ``UserView.Decode.ScalarFpSafety.fpDiv_safe
  | ``Forms.ScalarFP.fpMulAdd => some ``UserView.Decode.ScalarFpSafety.fpMulAdd_safe
  | ``Forms.ScalarFP.Precision.convert => some ``UserView.Decode.ScalarFpSafety.precisionConvert_safe
  | ``Forms.ScalarFP.Convert.integerToFloatAt => some ``UserView.Decode.ScalarFpSafety.intToFloatAt_safe
  | ``Forms.ScalarFP.ToFixed.floatToIntegerScaled => some ``UserView.Decode.ScalarFpSafety.floatToInteger_safe
  | ``Forms.ScalarFP.Compare.value => some ``UserView.Decode.ScalarFpSafety.compareValue_safe
  | ``Forms.ScalarFP.Sign.value => some ``UserView.Decode.ScalarFpSafety.sign_safe
  | ``Forms.ScalarFP.processNaNs => some ``UserView.Decode.ScalarFpSafety.processNaNs_safe
  | ``Forms.ScalarFP.processNaNs3 => some ``UserView.Decode.ScalarFpSafety.processNaNs3_safe
  | ``Forms.ScalarFP.processDenorms3 => some ``UserView.Decode.ScalarFpSafety.processDenorms3_safe
  | ``Forms.ScalarFP.RoundIntegral.compute => some ``UserView.Decode.ScalarFpSafety.roundIntegral_compute_safe
  | ``Forms.ScalarFP.RoundIntegralN.compute => some ``UserView.Decode.ScalarFpSafety.roundIntegralN_compute_safe
  | ``Forms.ScalarFP.SimdFromFixed.compute => some ``UserView.Decode.ScalarFpSafety.simdFromFixed_compute_safe
  | ``Forms.ScalarFP.ToInt.convertAt => some ``UserView.Decode.ScalarFpSafety.toInt_convertAt_safe
  | ``Forms.ScalarFP.MinMax.value => some ``UserView.Decode.ScalarFpSafety.minMax_value_safe
  | ``Forms.ScalarFP.Precision.convertWithMode => some ``UserView.Decode.ScalarFpSafety.precisionConvertWithMode_safe
  | ``Forms.ScalarFP.JavaScriptToInt.computation => some ``UserView.Decode.ScalarFpSafety.javaScriptToInt_computation_safe
  | _ => none

/-- One step on a `SafeRaises` goal: a library lemma by head, else the library's own stepper. -/
elab "sfp_lib_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``UserView.Decode.ScalarFpSafety.SafeRaises then
    let e := t.appArg!.consumeMData.headBeta
    if let some h := e.getAppFn.constName? then
      if let some rule := safeRule h then
        replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels rule))
        return
  evalTactic (← `(tactic| fp_value_safe_step))

macro "srf_step" : tactic => `(tactic| first | (apply effRF_of_safe) | sfp_lib_step)

/-- `srf_step`, skipped on raise-kind goals (where `effRF_of_safe` can never apply and fails slowly). -/
elab "srf_step_g" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  if isRK t then throwError "srf_step_g: raise-kind goal"
  evalTactic (← `(tactic| srf_step))

/-- Unfold the program's head constant one step (wrappers with no rule, e.g. non-exposed form bodies). -/
elab "srk_delta" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isRK tgt do throwError "not a raise-kind goal"
  let args := tgt.getAppArgs
  let p := args.back!.consumeMData.headBeta
  let some c := p.getAppFn.constName? | throwError "srk_delta: no constant head"
  if (← getEnv).isConstructor c then throwError "srk_delta: constructor head"
  match ← delta? p (· == c) with
  | some p' => replaceMainGoal [← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.pop.push p'.headBeta))]
  | none => evalTactic (← `(tactic| unfold $(mkIdent c)))

macro "ssimd_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

/-- The general census tactic is the SIMD one (wrapper rules, sequencing, continuations). -/
macro "srk_cases" : tactic => `(tactic| ssimd_rk_cases)

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
