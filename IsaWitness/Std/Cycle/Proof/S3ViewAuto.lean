/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ViewQuiet
public import IsaWitness.Std.Cycle.Proof.S3RaisesSimd
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Kit.UserView.ExclusiveEffectsAuto
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public meta import IsaWitness.Std.Kit.LiftableCheck

/-!
# S3 (c): a stepper for `Prog.ViewQuiet entryReadLocs`

`view_cases` (plain) and `simd_view_cases` (SIMD wrappers) prove `ViewQuiet entryReadLocs` for every case program:
a register update either lands in `quietLocs` (the census data locations other than NZCV, disjoint from the entry
reads) or is late (nothing after it calls, and it raises only UNDEFINED/SEE/UNPREDICTABLE).
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts

namespace IsaWitness.Std.Cycle.Proof.S3ViewAuto
set_option maxHeartbeats 2000000

local notation "VQ" => Prog.ViewQuiet IsaWitness.Std.Exception.Iesb.entryReadLocs

/-- The census data locations that no exception entry reads. -/
@[expose] public def quietLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
  [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .bBool .SPESampleSubclassValid,
   .field .SP_EL0, .field .FPSR, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
   .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible]

public theorem quiet_disj : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ quietLocs, LocAlg.overlap r l = false := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel

/-- Negative control: NZCV is not quiet. -/
public theorem nzcv_not_quiet : ¬ ∀ r ∈ Exception.Iesb.entryReadLocs, LocAlg.overlap r .nzcv = false := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel

public theorem vq_setRegs {g fp fr} {k : Prog}
    (h : ∀ l ∈ fp, l ∈ quietLocs) (hk : VQ k) : VQ (.setRegs g fp fr k) :=
  .setRegs (fun r hr l hl => quiet_disj r hr l (h l hl)) hk

public theorem vq_late {g fp fr} {k : Prog}
    (hc : k.Calls []) (hr : k.Raises [.undefined, .see, .unpredictable]) : VQ (.setRegs g fp fr k) :=
  .setRegsLate (Prog.late_iff.mpr ⟨hc, hr⟩)

/-! ## SIMD wrapper rules -/

private theorem closedV : ControlClosed (fun p => VQ p) := ⟨Prog.ViewQuiet.test, Prog.ViewQuiet.bump⟩

public theorem vq_closed : ControlClosed (fun p => VQ p) := closedV

public theorem vq_askEL2 {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (SimdAccess.askEL2 k) := askEL2 closedV h
public theorem vq_askHost {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (SimdAccess.askHost k) := askHost closedV h
public theorem vq_askFullA64 {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (SimdAccess.askFullA64 k) :=
  askFullA64 closedV h
public theorem vq_askEL0Mode {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (VectorEnable.askEL0Mode k) :=
  askEL0Mode closedV h
public theorem vq_queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, VQ (k b)) :
    VQ (VectorEnable.queryMode stream k) := queryMode closedV stream h
public theorem vq_askEnabled {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (VectorEnable.askEnabled k) :=
  askEnabled closedV h
public theorem vq_lengthSetup (stream : Bool) {p : Prog} (h : VQ p) : VQ (SimdLength.lengthSetup stream p) :=
  lengthSetup closedV stream h
public theorem vq_fpTrap (el : BitVec 2) : VQ (SimdAccess.fpTrap el) := .call (fun _ => .done)
public theorem vq_streamingTrap : VQ SimdAccess.streamingTrap :=
  SimdControlFacts.streamingTrap closedV (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ =>
    .call (fun _ => .done)))))
public theorem vq_checkEL3 {p : Prog} (h : VQ p) : VQ (SimdAccess.checkEL3 p) :=
  SimdControlFacts.checkEL3 closedV h vq_fpTrap .raise
public theorem vq_checkCptr {p : Prog} (h : VQ p) : VQ (SimdAccess.checkCptr p) :=
  SimdControlFacts.checkCptr closedV h vq_fpTrap .raise
public theorem vq_checkFpen {p : Prog} (h : VQ p) : VQ (SimdAccess.checkFpen p) :=
  SimdControlFacts.checkFpen closedV h vq_fpTrap .raise
public theorem vq_checkStreaming {p : Prog} (h : VQ p) : VQ (SimdAccess.checkStreaming p) :=
  SimdControlFacts.checkStreaming closedV h vq_streamingTrap
public theorem vq_checkAdvSimd {p : Prog} (h : VQ p) : VQ (SimdAccess.checkAdvSimd p) :=
  vq_checkFpen (vq_checkStreaming h)
public theorem vq_bumps (sites : List Nat) {p : Prog} (h : VQ p) : VQ (sites.foldr Prog.bump p) :=
  closedV.bumps sites h

/-! ## Scalar FP effect programs -/

private theorem fpsr_quiet : ∀ l ∈ [Loc.field .FPSR], l ∈ quietLocs := by decide

public theorem vq_processException (except : FPExc) (fpcr : BitVec 64) {k : Prog} (h : VQ k) :
    VQ (Forms.ScalarFP.processException except fpcr k) := by
  have takeV (el : BitVec 2) (rec : ExceptionRecord) : VQ (Forms.ScalarFP.take el rec) := .call (fun _ => .done)
  have enterV (rec : ExceptionRecord) : VQ (Forms.ScalarFP.enter rec) := by
    apply vq_askEL2
    intro enabled
    cases enabled
    · exact takeV _ _
    · exact .test (takeV _ _) (takeV _ _)
  have trap (acc : BitVec 8) : VQ (Forms.ScalarFP.trapProgram acc) :=
    .choose (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ => enterV _))))
  have signal : VQ (Forms.ScalarFP.takeFP except) := .choose (fun _ => .bump (trap _))
  have sticky : VQ (Forms.ScalarFP.setFlag except k) := vq_setRegs fpsr_quiet h
  apply Prog.ViewQuiet.bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (vq_askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

/-- An FP effect tree lowered onto quiet continuations is quiet: its own writes are FPSR only. -/
public theorem vq_lower {α : Type} (m : Forms.ScalarFP.Effects α) (k : α → Prog) (tail : ∀ a, VQ (k a)) :
    VQ (m.lower k) := by
  induction m with
  | pure a => exact tail a
  | alternate next ih => exact .peek ih
  | query control next ih =>
    cases control
    · exact ih false
    · exact .peek ih
    · exact vq_askFullA64 ih
  | ufc next ih => exact vq_setRegs fpsr_quiet ih
  | tinyRound fpexc next ih => cases fpexc; exact ih; exact vq_setRegs fpsr_quiet ih
  | bump site next ih => exact .bump ih
  | choose site generator h recorded next ih => exact .choose ih
  | fpException except fpcr next ih => exact vq_processException except fpcr ih
  | raise e => exact .raise

/-! ## Exclusive stores: constrained-unpredictable dispatch -/

public theorem vq_eod {p : Prog} (bti : Bool) (h : VQ p) : VQ (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

public theorem vq_cu (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, VQ (k b)) :
    VQ (LdstKit.ExclStoreCU.cuStep site overlap bti k) := by
  cases overlap
  · exact h false
  · refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact vq_eod bti .raise

/-! ## Lane loops -/

public theorem vq_range {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, VQ (k v)) → VQ (step i a k)) (finish : ∀ a, VQ (next a)) :
    VQ (RangeTransfer.program count step accum next) :=
  RangeTransfer.program_property (fun p => VQ p) count step accum next each finish

/-! ## Tactics -/

private meta def isVQ (t : Expr) : Bool := t.getAppFn.isConstOf ``Prog.ViewQuiet

/-- Put the program of a `ViewQuiet` goal in head normal form (plain stepper). -/
elab "view_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless isVQ t do throwError "view_head: not a ViewQuiet goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← IsaWitness.Std.UserView.LiftableCheck.step p
  if p' == p then throwError "view_head: already in head form"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'))]

/-- The program head of a `ViewQuiet` goal, if any. -/
private meta def vqHead : TacticM (Option Name) := do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless isVQ t do return none
  return t.getAppArgs.back!.getAppFn.constName?

/-- `constructor` on a `ViewQuiet` goal whose program is not a register update. -/
elab "view_ctor" : tactic => withMainContext do
  let some h ← vqHead | throwError "view_ctor: not a ViewQuiet goal"
  if h == ``Prog.setRegs then throwError "view_ctor: register update"
  unless (← getEnv).isConstructor h do throwError "view_ctor: head {h} is not a program constructor"
  let .str pre c := h | throwError "view_ctor: anonymous head"
  unless pre == ``Prog do throwError "view_ctor: {h} is not a program constructor"
  evalTactic (← `(tactic| apply $(mkIdent (Name.str ``Prog.ViewQuiet c))))

/-- Is the main goal a `ViewQuiet` goal on a register update? -/
elab "view_isSet" : tactic => withMainContext do
  let some h ← vqHead | throwError "not a ViewQuiet goal"
  unless h == ``Prog.setRegs do throwError "not a register update"

macro "late_step" : tactic =>
  `(tactic| (first
    | (simp only [RaiseKind.of, List.mem_cons, List.mem_singleton, reduceCtorEq, or_true, true_or, or_false,
        List.not_mem_nil]; done)
    | raises_step
    | effect_step))

/-- An FP effect tree: `vq_lower`, without unfolding the tree. -/
elab "view_lower" : tactic => withMainContext do
  let some h ← vqHead | throwError "not a ViewQuiet goal"
  unless h == ``Forms.ScalarFP.Effects.lower do throwError "not an FP effect tree"
  evalTactic (← `(tactic| (refine vq_lower _ _ ?_; intro _)))

/-- A register update: into `quietLocs`, or late. -/
macro "view_set" : tactic =>
  `(tactic| (view_isSet; first
    | (refine Prog.ViewQuiet.setRegs ?_ ?_; · (rw [Exception.Iesb.entryReadLocs_eq]; decide))
    | (refine vq_setRegs ?_ ?_; · fp_close)
    | (refine vq_late ?_ ?_ <;> (repeat' late_step) <;> done)))

macro "view_step" : tactic =>
  `(tactic| (first
    | view_set
    | view_ctor
    | (intro _)
    | (refine vq_bumps _ ?_)
    | view_lower
    | view_head
    | split))

/-- Exclusive-store dispatch: `vq_cu` / `vq_eod` without unfolding the dispatch. -/
elab "excl_view_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isVQ target do throwError "not a ViewQuiet goal"
  let args := target.getAppArgs
  let stop := fun (h : Name) => h == ``LdstKit.ExclStoreCU.cuStep || h == ``EodCases.eodW
  let program ← IsaWitness.Std.UserView.LiftableCheck.step args.back! (stop := stop)
  let some head := program.getAppFn.constName? | throwError "program has no visible head"
  let rule ← if head == ``LdstKit.ExclStoreCU.cuStep then pure ``vq_cu
    else if head == ``EodCases.eodW then pure ``vq_eod
    else throwError "no exclusive rule for {head}"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))

macro "excl_view_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | excl_view_step | view_step)))

macro "view_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' view_step))

private meta def wrapperSuffix : Name → Option String
  | ``SimdAccess.askEL2 => some "askEL2"
  | ``SimdAccess.askHost => some "askHost"
  | ``SimdAccess.askFullA64 => some "askFullA64"
  | ``SimdAccess.fpTrap => some "fpTrap"
  | ``SimdAccess.checkEL3 => some "checkEL3"
  | ``SimdAccess.checkCptr => some "checkCptr"
  | ``SimdAccess.checkFpen => some "checkFpen"
  | ``SimdAccess.checkStreaming => some "checkStreaming"
  | ``SimdAccess.checkAdvSimd => some "checkAdvSimd"
  | ``SimdAccess.streamingTrap => some "streamingTrap"
  | ``VectorEnable.askEL0Mode => some "askEL0Mode"
  | ``VectorEnable.queryMode => some "queryMode"
  | ``VectorEnable.askEnabled => some "askEnabled"
  | ``SimdLength.lengthSetup => some "lengthSetup"
  | ``Forms.ScalarFP.Effects.lower => some "lower"
  | ``Forms.ScalarFP.processException => some "processException"
  | ``RangeTransfer.program => some "range"
  | _ => none

private meta partial def expose (e : Expr) (fuel : Nat := 400) : MetaM Expr := do
  if fuel = 0 then throwError "SIMD view head normalization exhausted its fuel"
  let e ← whnfCore e
  if let .proj name field value := e then
    let value' ← expose value (fuel - 1)
    if value' == value then return e
    else return ← expose (.proj name field value') (fuel - 1)
  let some head := e.getAppFn.constName? | return e
  if (wrapperSuffix head).isSome || IsaWitness.Std.UserView.LiftableCheck.stopHeads.contains head ||
      head == ``List.foldr then return e
  if (← getEnv).isConstructor head || (← isMatcher head) then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | none => return e
  | some e' => expose e' (fuel - 1)

/-- One SIMD step on a `ViewQuiet` goal: a wrapper rule, or expose the head (register updates go to `view_set`). -/
elab "simd_view_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isVQ target do throwError "not a ViewQuiet goal"
  let args := target.getAppArgs
  let program ← expose args.back!
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal [updated]
  if let some suffix := wrapperSuffix head then
    let rule := Name.str `IsaWitness.Std.Cycle.Proof.S3ViewAuto ("vq_" ++ suffix)
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if head == ``List.foldr then
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels ``vq_bumps))
  else if head == ``Prog.setRegs then
    evalTactic (← `(tactic| view_set))
  else if (← getEnv).isConstructor head then
    let .str pre c := head | throwError "anonymous head"
    unless pre == ``Prog do throwError "{head} is not a program constructor"
    evalTactic (← `(tactic| apply $(mkIdent (Name.str ``Prog.ViewQuiet c))))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported SIMD program head {head}"

macro "simd_view_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | (rename_i hk; exact hk _) | simd_view_step | (intro _))))

end IsaWitness.Std.Cycle.Proof.S3ViewAuto
