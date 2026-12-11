/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeClean
public import IsaWitness.Std.Cycle.Proof.S3RaisesAuto
public import IsaWitness.Std.Kit.SimdEffectFacts
public meta import IsaWitness.Std.Kit.LiftableCheck

/-!
# S3 (c): `Prog.Raises seeFreeKinds` for SIMD programs

Raise-kind rules for the SIMD control wrappers (`SimdControlFacts`, with `Raises seeFreeKinds` as the closed property;
every trap the wrappers raise is `Undefined`), and `ssimd_raises_cases`, the SIMD stepper of
`UserView.SimdEffectsAuto` specialised to raise-kind goals.
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SimdControlFacts

namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd

local notation "RK" => Prog.Raises IsaWitness.Std.Cycle.Proof.seeFreeKinds

private theorem closedR : ControlClosed (fun p => RK p) := ⟨Prog.Raises.test, Prog.Raises.bump⟩

private theorem undefR : RK (.raise (fun _ => .Error_Undefined ())) :=
  .raise fun _ => by simp [RaiseKind.of, IsaWitness.Std.Cycle.Proof.seeFreeKinds_eq]

public theorem raises_askEL2 {k : Bool → Prog} (h : ∀ b, RK (k b)) : RK (SimdAccess.askEL2 k) := askEL2 closedR h
public theorem raises_askHost {k : Bool → Prog} (h : ∀ b, RK (k b)) : RK (SimdAccess.askHost k) := askHost closedR h
public theorem raises_askFullA64 {k : Bool → Prog} (h : ∀ b, RK (k b)) : RK (SimdAccess.askFullA64 k) :=
  askFullA64 closedR h
public theorem raises_askEL0Mode {k : Bool → Prog} (h : ∀ b, RK (k b)) : RK (VectorEnable.askEL0Mode k) :=
  askEL0Mode closedR h
public theorem raises_queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, RK (k b)) :
    RK (VectorEnable.queryMode stream k) := queryMode closedR stream h
public theorem raises_askEnabled {k : Bool → Prog} (h : ∀ b, RK (k b)) : RK (VectorEnable.askEnabled k) :=
  askEnabled closedR h
public theorem raises_lengthSetup (stream : Bool) {p : Prog} (h : RK p) : RK (SimdLength.lengthSetup stream p) :=
  lengthSetup closedR stream h
public theorem raises_fpTrap (el : BitVec 2) : RK (SimdAccess.fpTrap el) := .call (fun _ => .done)
public theorem raises_streamingTrap : RK SimdAccess.streamingTrap :=
  SimdControlFacts.streamingTrap closedR (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ =>
    .call (fun _ => .done)))))
public theorem raises_checkEL3 {p : Prog} (h : RK p) : RK (SimdAccess.checkEL3 p) :=
  SimdControlFacts.checkEL3 closedR h raises_fpTrap undefR
public theorem raises_checkCptr {p : Prog} (h : RK p) : RK (SimdAccess.checkCptr p) :=
  SimdControlFacts.checkCptr closedR h raises_fpTrap undefR
public theorem raises_checkFpen {p : Prog} (h : RK p) : RK (SimdAccess.checkFpen p) :=
  SimdControlFacts.checkFpen closedR h raises_fpTrap undefR
public theorem raises_checkStreaming {p : Prog} (h : RK p) : RK (SimdAccess.checkStreaming p) :=
  SimdControlFacts.checkStreaming closedR h raises_streamingTrap
public theorem raises_checkAdvSimd {p : Prog} (h : RK p) : RK (SimdAccess.checkAdvSimd p) :=
  raises_checkFpen (raises_checkStreaming h)
public theorem raises_bumps (sites : List Nat) {p : Prog} (h : RK p) : RK (sites.foldr Prog.bump p) :=
  closedR.bumps sites h

/-- Raise kinds are monotone in the allowed list. -/
public theorem raises_mono {ks ks' : List RaiseKind} (hk : ∀ k ∈ ks, k ∈ ks') {p : Prog} (h : p.Raises ks) :
    p.Raises ks' := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise h => exact .raise fun s => hk _ (h s)

/-- A program that never raises raises only allowed kinds. -/
public theorem raises_of_noRaise {p : Prog} (h : p.NoRaise) : RK p :=
  raises_mono (fun _ h => absurd h (List.not_mem_nil)) (Prog.raises_nil_of_noRaise h)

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
  | _ => none

private meta partial def expose (e : Expr) (fuel : Nat := 400) : MetaM Expr := do
  if fuel = 0 then throwError "SIMD raise head normalization exhausted its fuel"
  let e ← whnfCore e
  if let .proj name field value := e then
    let value' ← expose value (fuel - 1)
    if value' == value then return e
    else return ← expose (.proj name field value') (fuel - 1)
  let some head := e.getAppFn.constName? | return e
  if (wrapperSuffix head).isSome || IsaWitness.Std.UserView.LiftableCheck.stopHeads.contains head || head == ``List.foldr then return e
  if (← getEnv).isConstructor head || (← isMatcher head) then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | none => return e
  | some e' => expose e' (fuel - 1)

/-- Advance one `Prog.Raises` goal using a wrapper rule or one outer program constructor. -/
elab "ssimd_raise_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.getAppFn.isConstOf ``Prog.Raises do throwError "not a raise-kind goal"
  let args := target.getAppArgs
  let program ← expose args.back!
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal [updated]
  if let some suffix := wrapperSuffix head then
    let rule := Name.str `IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd ("raises_" ++ suffix)
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if head == ``List.foldr then
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels ``raises_bumps))
  else if (← getEnv).isConstructor head then
    evalTactic (← `(tactic| constructor))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported SIMD program head {head}"

macro "ssimd_raises_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first
      | assumption
      | ssimd_raise_step
      | (simp only [RaiseKind.of, IsaWitness.Std.Cycle.Proof.seeFreeKinds_eq, List.mem_cons, List.mem_singleton,
          reduceCtorEq, or_true, true_or, or_false, List.not_mem_nil]; done)
      | (intro _))))

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
