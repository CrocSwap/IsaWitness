/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3RaisesMore
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public meta import IsaWitness.Std.Kit.LiftableCheck

/-!
# S3 (c): `Prog.DrawsSafe` census stepper

Census field 6 of `PartTakenCensusOK`: every `choose` node of every census program draws safely (`Undef.Safe`).
The stepper mirrors `S3RaisesMore.simd_rk_cases`: constructor rules from the `Prog.DrawsSafe` iff lemmas, the
SIMD control wrappers through `SimdControlFacts.ControlClosed`, lane loops, sequencing, lowered FP effect trees
(whose `choose` nodes carry their own purity proof) and the FP exception branch. Draw leaves are closed by
`ds_safe`: unconstrained kinds are `True`, `range` by `decide`, model generators by computation.
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts

namespace IsaWitness.Std.Cycle.Proof.S3DrawsAuto
set_option maxHeartbeats 2000000

local notation "DS" => Prog.DrawsSafe

/-! ## Constructor rules -/

public theorem ds_done : DS .done := Prog.DrawsSafe.done
public theorem ds_raise {e : State → exception} : DS (.raise e) := Prog.DrawsSafe.raise
public theorem ds_setRegs {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} {k : Prog}
    (h : DS k) : DS (.setRegs g fp fr k) := Prog.DrawsSafe.setRegs_iff.2 h
public theorem ds_bump {site : Nat} {k : Prog} (h : DS k) : DS (.bump site k) := Prog.DrawsSafe.bump_iff.2 h
public theorem ds_skip {ks : Regs → List Nat} {k : Prog} (h : DS k) : DS (.skip ks k) :=
  Prog.DrawsSafe.skip_iff.2 h
public theorem ds_peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, DS (k v)) : DS (.peek f k) :=
  Prog.DrawsSafe.peek_iff.2 h
public theorem ds_choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} (hu : u.Safe) (h : ∀ v, DS (k v)) :
    DS (.choose site u k) := Prog.DrawsSafe.choose hu h
public theorem ds_test {c : State → Bool} {t e : Prog} (ht : DS t) (he : DS e) : DS (.test c t e) :=
  Prog.DrawsSafe.test_iff.2 ⟨ht, he⟩
public theorem ds_call {α : Type} {c : State → Call α} {k : α → Prog} (h : ∀ v, DS (k v)) : DS (.call c k) :=
  Prog.DrawsSafe.call_iff.2 h

private theorem closedDS : ControlClosed (fun p => DS p) := ⟨ds_test, ds_bump⟩

/-! ## Draw leaves -/

/-- A pure draw is safe: an empty `range` would throw `Unreachable`, contradicting purity. -/
public theorem undef_safe_of_pure {α : Type} {u : Undef α} (h : u.Pure) : u.Safe := by
  cases u with
  | range lo hi =>
    show lo ≤ hi
    by_cases hle : lo ≤ hi
    · exact hle
    · obtain ⟨v, hv⟩ := h default default
      simp only [Undef.run, PreSail.undefined_range_at, ArmFull.undefined_range_at, hle, if_false] at hv
      cases hv
  | model g => exact h
  | _ => trivial

public theorem safe_bits (n : Nat) : (Undef.bits n).Safe := trivial
public theorem safe_bool : (Undef.bool).Safe := trivial
public theorem safe_int : (Undef.int).Safe := trivial
public theorem safe_nat : (Undef.nat).Safe := trivial
public theorem safe_real {R : Type} [SailReal R] : (Undef.real : Undef R).Safe := trivial
public theorem safe_range {lo hi : Int} (h : lo ≤ hi) : (Undef.range lo hi).Safe := h
public theorem safe_model {g : ModelGen} (h : (Undef.model g).Pure) : (Undef.model g).Safe := h

/-- Close an `Undef.Safe` goal. -/
macro "ds_safe" : tactic => `(tactic| first
  | exact trivial
  | (apply safe_range; decide)
  | (apply safe_model; intro _ _; exact ⟨_, rfl⟩)
  | (apply safe_model; assumption))

/-! ## Wrapper rules -/

public theorem ds_bumps (sites : List Nat) {p : Prog} (h : DS p) : DS (sites.foldr Prog.bump p) :=
  closedDS.bumps sites h
public theorem ds_askEL2 {k : Bool → Prog} (h : ∀ b, DS (k b)) : DS (SimdAccess.askEL2 k) := askEL2 closedDS h
public theorem ds_askHost {k : Bool → Prog} (h : ∀ b, DS (k b)) : DS (SimdAccess.askHost k) := askHost closedDS h
public theorem ds_askFullA64 {k : Bool → Prog} (h : ∀ b, DS (k b)) : DS (SimdAccess.askFullA64 k) :=
  askFullA64 closedDS h
public theorem ds_askEL0Mode {k : Bool → Prog} (h : ∀ b, DS (k b)) : DS (VectorEnable.askEL0Mode k) :=
  askEL0Mode closedDS h
public theorem ds_queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, DS (k b)) :
    DS (VectorEnable.queryMode stream k) := queryMode closedDS stream h
public theorem ds_askEnabled {k : Bool → Prog} (h : ∀ b, DS (k b)) : DS (VectorEnable.askEnabled k) :=
  askEnabled closedDS h
public theorem ds_lengthSetup (stream : Bool) {p : Prog} (h : DS p) : DS (SimdLength.lengthSetup stream p) :=
  lengthSetup closedDS stream h
public theorem ds_fpTrap (el : BitVec 2) : DS (SimdAccess.fpTrap el) := ds_call fun _ => ds_done
private theorem ds_undef : DS (.raise (fun _ => .Error_Undefined ())) := ds_raise

public theorem ds_streamingTrap : DS SimdAccess.streamingTrap := by
  unfold SimdAccess.streamingTrap
  refine ds_askEL2 fun b => ?_
  unfold SimdAccess.enterStreamingTrap
  repeat' (first
    | ds_safe
    | (refine ds_choose ?_ fun _ => ?_)
    | (refine ds_call fun _ => ?_)
    | exact ds_done
    | (refine ds_test ?_ ?_)
    | split
    | (unfold SimdAccess.testRegs)
    | (unfold SimdAccess.enterStreamingTrap))

public theorem ds_checkEL3 {p : Prog} (h : DS p) : DS (SimdAccess.checkEL3 p) :=
  SimdControlFacts.checkEL3 closedDS h ds_fpTrap ds_undef
public theorem ds_checkCptr {p : Prog} (h : DS p) : DS (SimdAccess.checkCptr p) :=
  SimdControlFacts.checkCptr closedDS h ds_fpTrap ds_undef
public theorem ds_checkFpen {p : Prog} (h : DS p) : DS (SimdAccess.checkFpen p) :=
  SimdControlFacts.checkFpen closedDS h ds_fpTrap ds_undef
public theorem ds_checkStreaming {p : Prog} (h : DS p) : DS (SimdAccess.checkStreaming p) :=
  SimdControlFacts.checkStreaming closedDS h ds_streamingTrap
public theorem ds_checkAdvSimd {p : Prog} (h : DS p) : DS (SimdAccess.checkAdvSimd p) :=
  ds_checkFpen (ds_checkStreaming h)

public theorem ds_eod {p : Prog} (bti : Bool) (h : DS p) : DS (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact ds_test (ds_call fun _ => h) h

public theorem ds_cu (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, DS (k b)) :
    DS (LdstKit.ExclStoreCU.cuStep site overlap bti k) := by
  unfold LdstKit.ExclStoreCU.cuStep
  cases overlap
  · exact h false
  · refine ds_choose (safe_range (by decide)) fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact ds_eod bti ds_raise

public theorem ds_range {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, DS (k v)) → DS (step i a k)) (finish : ∀ a, DS (next a)) :
    DS (RangeTransfer.program count step accum next) :=
  RangeTransfer.program_property (fun p => DS p) count step accum next each finish

public theorem ds_processException (except : FPExc) (fpcr : BitVec 64) {k : Prog} (h : DS k) :
    DS (Forms.ScalarFP.processException except fpcr k) := by
  have takeD (el : BitVec 2) (rec : ExceptionRecord) : DS (Forms.ScalarFP.take el rec) := by
    unfold Forms.ScalarFP.take; exact ds_call fun _ => ds_done
  have enterD (rec : ExceptionRecord) : DS (Forms.ScalarFP.enter rec) := by
    unfold Forms.ScalarFP.enter
    refine ds_askEL2 fun enabled => ?_
    cases enabled
    · exact takeD _ _
    · exact ds_test (takeD _ _) (takeD _ _)
  have trap (acc : BitVec 8) : DS (Forms.ScalarFP.trapProgram acc) := by
    unfold Forms.ScalarFP.trapProgram
    repeat' (first | ds_safe | (refine ds_choose ?_ fun _ => ?_) | exact enterD _)
  have signal : DS (Forms.ScalarFP.takeFP except) := by
    unfold Forms.ScalarFP.takeFP
    exact ds_choose (safe_bits _) fun _ => ds_bump (trap _)
  have sticky : DS (Forms.ScalarFP.setFlag except k) := by
    unfold Forms.ScalarFP.setFlag; exact ds_setRegs h
  unfold Forms.ScalarFP.processException
  refine ds_bump ?_
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine ds_test (ds_askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

/-- A lowered FP effect tree draws safely: its `choose` nodes carry their own purity proof (`pureDraw`). -/
public theorem ds_lower {α : Type} (m : Forms.ScalarFP.Effects α) (k : α → Prog) (tail : ∀ a, DS (k a)) :
    DS (m.lower k) := by
  induction m with
  | pure a => exact tail a
  | alternate next ih => exact ds_peek fun b => ih b
  | query control next ih =>
    cases control
    · exact ih false
    · exact ds_peek fun b => ih b
    · exact ds_askFullA64 fun b => ih b
  | ufc next ih => exact ds_setRegs ih
  | tinyRound fpexc next ih => cases fpexc; exact ih; exact ds_setRegs ih
  | bump site next ih => exact ds_bump ih
  | choose site generator h recorded next ih =>
    exact ds_choose (undef_safe_of_pure h) fun a => ih a
  | fpException except fpcr next ih => exact ds_processException except fpcr ih
  | raise e => exact ds_raise

public theorem ds_thenProg {p q : Prog} (hp : DS p) (hq : DS q) : DS (p.thenProg q) := by
  induction p with
  | done => exact hq
  | setRegs g fp fr k ih => exact ds_setRegs (ih (Prog.DrawsSafe.setRegs_iff.1 hp))
  | bump site k ih => exact ds_bump (ih (Prog.DrawsSafe.bump_iff.1 hp))
  | skip ks k ih => exact ds_skip (ih (Prog.DrawsSafe.skip_iff.1 hp))
  | peek f k ih => exact ds_peek fun v => ih v (Prog.DrawsSafe.peek_iff.1 hp v)
  | choose site u k ih =>
    exact ds_choose (Prog.DrawsSafe.choose_iff.1 hp).1 fun v => ih v ((Prog.DrawsSafe.choose_iff.1 hp).2 v)
  | test c t e iht ihe =>
    exact ds_test (iht (Prog.DrawsSafe.test_iff.1 hp).1) (ihe (Prog.DrawsSafe.test_iff.1 hp).2)
  | call c k ih => exact ds_call fun v => ih v (Prog.DrawsSafe.call_iff.1 hp v)
  | raise e => exact ds_raise

/-! ## Tactics -/

private meta def isDS (t : Expr) : Bool := t.getAppFn.isConstOf ``Prog.DrawsSafe

private meta def ctorRule : Name → Option Name
  | ``Prog.done => some ``ds_done
  | ``Prog.raise => some ``ds_raise
  | ``Prog.setRegs => some ``ds_setRegs
  | ``Prog.bump => some ``ds_bump
  | ``Prog.skip => some ``ds_skip
  | ``Prog.peek => some ``ds_peek
  | ``Prog.choose => some ``ds_choose
  | ``Prog.test => some ``ds_test
  | ``Prog.call => some ``ds_call
  | _ => none

private meta def wrapperRule : Name → Option Name
  | ``SimdAccess.askEL2 => some ``ds_askEL2
  | ``SimdAccess.askHost => some ``ds_askHost
  | ``SimdAccess.askFullA64 => some ``ds_askFullA64
  | ``SimdAccess.fpTrap => some ``ds_fpTrap
  | ``SimdAccess.checkEL3 => some ``ds_checkEL3
  | ``SimdAccess.checkCptr => some ``ds_checkCptr
  | ``SimdAccess.checkFpen => some ``ds_checkFpen
  | ``SimdAccess.checkStreaming => some ``ds_checkStreaming
  | ``SimdAccess.checkAdvSimd => some ``ds_checkAdvSimd
  | ``SimdAccess.streamingTrap => some ``ds_streamingTrap
  | ``VectorEnable.askEL0Mode => some ``ds_askEL0Mode
  | ``VectorEnable.queryMode => some ``ds_queryMode
  | ``VectorEnable.askEnabled => some ``ds_askEnabled
  | ``SimdLength.lengthSetup => some ``ds_lengthSetup
  | ``Forms.ScalarFP.processException => some ``ds_processException
  | ``RangeTransfer.program => some ``ds_range
  | ``List.foldr => some ``ds_bumps
  | ``LdstKit.ExclStoreCU.cuStep => some ``ds_cu
  | ``EodCases.eodW => some ``ds_eod
  | ``Prog.thenProg => some ``ds_thenProg
  | ``Forms.ScalarFP.Effects.lower => some ``ds_lower
  | _ => none

private meta partial def expose (e : Expr) (fuel : Nat := 400) : MetaM Expr := do
  if fuel = 0 then throwError "draw-safety head normalization exhausted its fuel"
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

/-- One step on a `DrawsSafe` goal: constructor or wrapper rule by the exposed head, else case split. -/
elab "ds_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isDS target do throwError "not a draw-safety goal"
  let args := target.getAppArgs
  let program ← expose args.back!
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal [updated]
  if let some rule := (wrapperRule head).orElse fun _ => ctorRule head then
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported program head {head}"

/-- Close a continuation goal from a local `∀ v, DS (k v)`. -/
elab "ds_kont" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isDS tgt do throwError "not the expected goal"
  unless tgt.getAppArgs.back!.consumeMData.headBeta.getAppFn.isFVar do throwError "program head is not a local continuation"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← whnfR d.type).isForall do continue
    let ok ← observing? do
      let gs ← g.apply (mkFVar d.fvarId)
      unless gs.isEmpty do throwError "ds_kont: side goals"
    if ok.isSome then return
  throwError "ds_kont: no continuation hypothesis applies"

/-- Unfold the program's head constant one step (wrappers with no rule). -/
elab "ds_delta" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isDS tgt do throwError "not a draw-safety goal"
  let args := tgt.getAppArgs
  let p := args.back!.consumeMData.headBeta
  let some c := p.getAppFn.constName? | throwError "ds_delta: no constant head"
  if (← getEnv).isConstructor c then throwError "ds_delta: constructor head"
  match ← delta? p (· == c) with
  | some p' => replaceMainGoal [← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.pop.push p'.headBeta))]
  | none => evalTactic (← `(tactic| unfold $(mkIdent c)))

macro "ds_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | ds_kont | ds_safe | ds_step | (intro _) | split | contradiction | ds_delta)))

end IsaWitness.Std.Cycle.Proof.S3DrawsAuto
