/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Core.Tools.Replay
public meta import Lean
 
/-!
# C2a, part 1: each configuration query reads only `translationControlLocs`

`ActionRequires translationControlLocs` for every model query `cfgAt` makes (`q_*`), by the
    syntactic read
closure of `Kit.Closure.RL`. Leaves: the regime queries (`UserView.RegimeAgreement`), a `PSTATE`
    read whose
continuation uses only `EL` and `nRW` (`pstate_bind`), and register reads in the list (`c2_read`).
    Dead
IMPLEMENTATION DEFINED dispatch branches are pruned by deciding their closed string conditions.
    `S1TTBR` is
covered for the two regimes `cfgAt` admits (EL1&0, EL2&0); the walk parameters are in
    `C2aWalkParams`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
    IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Kit.Closure.RL

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C2a
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem closed : ClosedRL (Agree translationControlLocs)
    (fun {α : Type} (p : SailM α) => ActionRequires translationControlLocs p) :=
  actionRequires_closed translationControlLocs

private theorem useRegime {V : List Loc}
    (mem : ∀ l ∈ translationControlLocs, l ∈ V) : ∀ l ∈ regimeReads, l ∈ V := by
  intro l hl
  exact mem l (by revert l; decide)

/-- A `PSTATE` read whose continuation uses only `EL` and `nRW`. -/
theorem pstate_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p q : ProcState, p.EL = q.EL → p.nRW = q.nRW → k p = k q)
    (h : ∀ p, ActionRequires translationControlLocs (k p)) : ActionRequires translationControlLocs
        (readReg Register.PSTATE >>= k) :=
      by
  unfold ActionRequires
  intro V mem s t ha hm
  have e1 := SimdAccess.agree_pstateField ha .EL (mem _ (by decide))
  have e2 := SimdAccess.agree_pstateField ha .nRW (mem _ (by decide))
  change ResRel V SameNonRegs (k s.regs.PSTATE s) (k t.regs.PSTATE t)
  rw [hk s.regs.PSTATE t.regs.PSTATE e1 e2]
  exact actionRequires_run (h _) mem s t ha hm

/-- A `PSTATE` read whose continuation depends only on `p.EL` and `p.nRW` (O(1), no `simp`). -/
theorem pstate_el_nrw_bind {α : Type} (k : BitVec 2 → BitVec 1 → SailM α)
    (h : ∀ el nrw, ActionRequires translationControlLocs (k el nrw)) :
    ActionRequires translationControlLocs
      (readReg Register.PSTATE >>= fun p => k p.EL p.nRW) :=
  pstate_bind (fun p => k p.EL p.nRW)
    (fun _ _ h1 h2 => by rw [h1, h2]) (fun p => h p.EL p.nRW)

theorem agree_b2 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_2)
    (hm : Loc.bBitVec_2 k ∈ ls) : r.bank_BitVec_2 k = r'.bank_BitVec_2 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_2 k) (h _ hm); simpa [Loc.copy] using this

theorem agree_b128 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_128)
    (hm : Loc.bBitVec_128 k ∈ ls) : r.bank_BitVec_128 k = r'.bank_BitVec_128 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_128 k) (h _ hm); simpa [Loc.copy] using this

scoped macro "c2_read" : tactic => `(tactic| (
  intro a b h
  first
  | exact agree_b64 h _ (by decide)
  | exact agree_b32 h _ (by decide)
  | exact agree_bBool h _ (by decide)
  | exact SimdReg.agree_bInt h _ (by decide)
  | exact agree_b2 h _ (by decide)
  | exact agree_b128 h _ (by decide)
  | exact SimdAccess.agree_features h (by decide)
  | (trace_state; fail "c2_read: register outside the list")))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires translationControlLocs (IsFeatureImplemented f) := by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem Leaf.ArmFull.Functions.HaveEL (el : BitVec 2) : ActionRequires translationControlLocs
    (HaveEL el) :=
  by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : ActionRequires translationControlLocs
    (EL2Enabled u) :=
  by
  cases u
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useRegime mem)

theorem Leaf.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : ActionRequires
    translationControlLocs (ELUsingAArch32 el) :=
  by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.IsInHost (u : Unit) : ActionRequires translationControlLocs
    (IsInHost u) :=
  by
  cases u
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useRegime mem)

open Lean Meta Elab Tactic in
private meta def c2FastApply (rule : Expr) (g : MVarId) (goals : List (Nat × Nat)) :
    MetaM (Option (List MVarId)) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (xs, bis, concl) ← forallMetaTelescope (← inferType rule)
    unless ← isDefEq concl t do return none
    let goalIdx := goals.map (fun (i, _) => xs.size - 1 - i)
    for j in [0:xs.size] do
      if goalIdx.contains j then continue
      let m := xs[j]!.mvarId!
      if ← m.isAssigned then continue
      unless bis[j]! == .instImplicit do return none
      let some inst ← synthInstance? (← instantiateMVars (← m.getType)) | return none
      unless ← isDefEq xs[j]! inst do return none
    let mut out := []
    for (i, n) in goals do
      let x := xs[xs.size - 1 - i]!
      let ty ← instantiateMVars (← inferType x)
      let ty ← if n == 0 then pure ty else
        forallBoundedTelescope ty (some n) fun ys b => do mkForallFVars ys b.headBeta
      let gx ← mkFreshExprSyntheticOpaqueMVar ty
      x.mvarId!.assign gx
      let (_, g') ← gx.mvarId!.introN n
      out := out ++ [g']
    g.assign (← instantiateMVars (mkAppN rule xs))
    return some out

open Lean Meta Elab Tactic in
private meta def c2HasPstate (e : Expr) : Bool :=
  (e.find? fun sub => sub.constName? == some ``ArmFull.Register.PSTATE).isSome

open Lean Meta Elab Tactic in
private meta def c2TryPstateBind (cl : Expr) (g : MVarId) (rhs : Expr) :
    MetaM (Option (List MVarId)) :=
  g.withContext do
    let .lam n ty body bi := rhs.consumeMData | return none
    withLocalDeclD `el (mkApp (mkConst ``BitVec) (mkNatLit 2)) fun el =>
    withLocalDeclD `nrw (mkApp (mkConst ``BitVec) (mkNatLit 1)) fun nrw => do
      let rec replaceP (depth : Nat) (e : Expr) : Expr :=
        match e with
        | .app (.const ``ArmFull.ProcState.EL _) (.bvar i) =>
          if i == depth then el else e
        | .app (.const ``ArmFull.ProcState.nRW _) (.bvar i) =>
          if i == depth then nrw else e
        | .app f a => e.updateApp! (replaceP depth f) (replaceP depth a)
        | .lam n' t' b' bi' =>
          e.updateLambda! bi' (replaceP depth t') (replaceP (depth + 1) b')
        | .forallE n' t' b' bi' =>
          e.updateForall! bi' (replaceP depth t') (replaceP (depth + 1) b')
        | .letE n' t' v' b' nd =>
          e.updateLetE! (replaceP depth t') (replaceP depth v') (replaceP (depth + 1) b')
        | .mdata d b' => e.updateMData! (replaceP depth b')
        | .proj _ _ b' => e.updateProj! (replaceP depth b')
        | _ => e
      let body' := replaceP 0 body
      if body'.hasLooseBVar 0 then return none
      let k ← mkLambdaFVars #[el, nrw] body'
      let _ := (cl, n, ty, bi)
      let some sf ← synthInstance? (mkConst ``IsaWitness.ModelIface.Step.StepFacts) | return none
      let rule := mkApp (mkConst ``pstate_el_nrw_bind) sf
      let rule ← mkAppM' rule #[k]
      c2FastApply rule g [(0, 2)]

open Lean Meta Elab Tactic in
scoped elab "c2_fast_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (p0, isRun) := IsaWitness.Replay.goalProgram? t | failure
    let p := p0.consumeMData
    let some h := p.getAppFn.constName? | failure
    let args := p.getAppArgs
    let some sf ← synthInstance? (mkConst ``IsaWitness.ModelIface.Step.StepFacts) | failure
    let cl := mkApp (mkConst ``closed) sf
    let res : Option (List MVarId) ←
      if !isRun then
        if h == ``Bind.bind then
          if args.size >= 2 && c2HasPstate args[args.size - 2]! then
            c2TryPstateBind cl g args[args.size - 1]!
          else
            c2FastApply (← mkAppM ``ClosedRL.bind #[cl]) g [(1, 0), (0, 1)]
        else if h == ``ite then
          if args.size >= 2 && !args[1]!.hasFVar then
            pure none
          else
            c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.iteG #[cl]) g [(1, 0), (0, 0)]
        else if h == ``dite then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.diteG #[cl]) g [(1, 1), (0, 1)]
        else if h == ``Functor.map then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.mapG #[cl]) g [(0, 0)]
        else if h == ``Pure.pure then
          c2FastApply (← mkAppM ``ClosedRL.pure #[cl]) g []
        else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.occLabel then
          c2FastApply (← mkAppM ``ClosedRL.occLabel #[cl]) g []
        else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.choose then
          c2FastApply (← mkAppM ``ClosedRL.choose #[cl]) g []
        else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt then
          c2FastApply (← mkAppM ``ClosedRL.chooseAt #[cl]) g []
        else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.logEvent then
          c2FastApply (← mkAppM ``ClosedRL.logEvent #[cl]) g []
        else if h == ``EStateM.throw then
          c2FastApply (← mkAppM ``ClosedRL.throw #[cl]) g []
        else if h == ``ArmFull.assert then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.assertG #[cl]) g []
        else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.runME #[cl]) g [(0, 0)]
        else if h == ``ArmFull.SailME.run then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.runSME #[cl]) g [(0, 0)]
        else
          pure none
      else
        if h == ``Bind.bind then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.bindE #[cl]) g [(1, 0), (0, 1)]
        else if h == ``ite then
          if args.size >= 2 && !args[1]!.hasFVar then
            pure none
          else
            c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.iteE #[cl]) g [(1, 0), (0, 0)]
        else if h == ``dite then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.diteE #[cl]) g [(1, 1), (0, 1)]
        else if h == ``Pure.pure then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.pureE #[cl]) g []
        else if h == ``MonadExcept.throw || h == ``MonadExceptOf.throw then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.throwE #[cl]) g []
        else if h == ``ExceptT.lift then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.liftE #[cl]) g [(0, 0)]
        else if h == ``MonadLiftT.monadLift || h == ``MonadLift.monadLift || h == ``liftM then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.monadLiftE #[cl]) g [(0, 0)]
        else if h == ``Functor.map then
          c2FastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.mapE #[cl]) g [(0, 0)]
        else
          pure none
    let some gs := res | failure
    replaceMainGoal gs

scoped macro "c2_route" : tactic => `(tactic| repeat'
  first
  | c2_fast_step
  | (ev_head Bind.bind; refine pstate_bind _ (fun p q h1 h2 => by simp only [h1, h2]) (fun _ => ?_))
  | (ev_head ite; simp (config := { decide := true }) only [ite_true, ite_false, Bool.false_eq_true,
                                                            ↓reduceIte])
  | rl_heads closed resolving c2_read
  | ev_known_i IsaWitness.Std.ArchFacts.C2a.Leaf
  | rl_prims closed resolving c2_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

-- Shared feature/config helpers proved once as `Leaf.*` so `C2aClosure` and `C2aWalkParams`
-- do not re-unfold them inline across regimes.
private theorem p_HaveRME : ActionRequires translationControlLocs (HaveRME ()) := by
  unfold HaveRME; c2_route
theorem Leaf.ArmFull.Functions.HaveRME (u : Unit) :
    ActionRequires translationControlLocs (HaveRME u) := by cases u; exact p_HaveRME

private theorem p_Have128BitDescriptorExt :
    ActionRequires translationControlLocs (Have128BitDescriptorExt ()) := by
  unfold Have128BitDescriptorExt; c2_route
theorem Leaf.ArmFull.Functions.Have128BitDescriptorExt (u : Unit) :
    ActionRequires translationControlLocs (Have128BitDescriptorExt u) := by
  cases u; exact p_Have128BitDescriptorExt

private theorem p_Have52BitIPAAndPASpaceExt :
    ActionRequires translationControlLocs (Have52BitIPAAndPASpaceExt ()) := by
  unfold Have52BitIPAAndPASpaceExt; c2_route
theorem Leaf.ArmFull.Functions.Have52BitIPAAndPASpaceExt (u : Unit) :
    ActionRequires translationControlLocs (Have52BitIPAAndPASpaceExt u) := by
  cases u; exact p_Have52BitIPAAndPASpaceExt

private theorem p_HaveAIEExt : ActionRequires translationControlLocs (HaveAIEExt ()) := by
  unfold HaveAIEExt; c2_route
theorem Leaf.ArmFull.Functions.HaveAIEExt (u : Unit) :
    ActionRequires translationControlLocs (HaveAIEExt u) := by cases u; exact p_HaveAIEExt

private theorem p_HaveAccessFlagUpdateExt :
    ActionRequires translationControlLocs (HaveAccessFlagUpdateExt ()) := by
  unfold HaveAccessFlagUpdateExt; c2_route
theorem Leaf.ArmFull.Functions.HaveAccessFlagUpdateExt (u : Unit) :
    ActionRequires translationControlLocs (HaveAccessFlagUpdateExt u) := by
  cases u; exact p_HaveAccessFlagUpdateExt

private theorem p_HaveAccessFlagUpdateForTableExt :
    ActionRequires translationControlLocs (HaveAccessFlagUpdateForTableExt ()) := by
  unfold HaveAccessFlagUpdateForTableExt; c2_route
theorem Leaf.ArmFull.Functions.HaveAccessFlagUpdateForTableExt (u : Unit) :
    ActionRequires translationControlLocs (HaveAccessFlagUpdateForTableExt u) := by
  cases u; exact p_HaveAccessFlagUpdateForTableExt

private theorem p_HaveDirtyBitModifierExt :
    ActionRequires translationControlLocs (HaveDirtyBitModifierExt ()) := by
  unfold HaveDirtyBitModifierExt; c2_route
theorem Leaf.ArmFull.Functions.HaveDirtyBitModifierExt (u : Unit) :
    ActionRequires translationControlLocs (HaveDirtyBitModifierExt u) := by
  cases u; exact p_HaveDirtyBitModifierExt

private theorem p_HaveE0PDExt : ActionRequires translationControlLocs (HaveE0PDExt ()) := by
  unfold HaveE0PDExt; c2_route
theorem Leaf.ArmFull.Functions.HaveE0PDExt (u : Unit) :
    ActionRequires translationControlLocs (HaveE0PDExt u) := by cases u; exact p_HaveE0PDExt

private theorem p_HaveFeatCMOW : ActionRequires translationControlLocs (HaveFeatCMOW ()) := by
  unfold HaveFeatCMOW; c2_route
theorem Leaf.ArmFull.Functions.HaveFeatCMOW (u : Unit) :
    ActionRequires translationControlLocs (HaveFeatCMOW u) := by cases u; exact p_HaveFeatCMOW

private theorem p_HaveFeatMEC : ActionRequires translationControlLocs (HaveFeatMEC ()) := by
  unfold HaveFeatMEC; c2_route
theorem Leaf.ArmFull.Functions.HaveFeatMEC (u : Unit) :
    ActionRequires translationControlLocs (HaveFeatMEC u) := by cases u; exact p_HaveFeatMEC

private theorem p_HaveMTE2Ext : ActionRequires translationControlLocs (HaveMTE2Ext ()) := by
  unfold HaveMTE2Ext; c2_route
theorem Leaf.ArmFull.Functions.HaveMTE2Ext (u : Unit) :
    ActionRequires translationControlLocs (HaveMTE2Ext u) := by cases u; exact p_HaveMTE2Ext

private theorem p_HaveMTE4Ext : ActionRequires translationControlLocs (HaveMTE4Ext ()) := by
  unfold HaveMTE4Ext; c2_route
theorem Leaf.ArmFull.Functions.HaveMTE4Ext (u : Unit) :
    ActionRequires translationControlLocs (HaveMTE4Ext u) := by cases u; exact p_HaveMTE4Ext

private theorem p_HavePACExt : ActionRequires translationControlLocs (HavePACExt ()) := by
  unfold HavePACExt; c2_route
theorem Leaf.ArmFull.Functions.HavePACExt (u : Unit) :
    ActionRequires translationControlLocs (HavePACExt u) := by cases u; exact p_HavePACExt

private theorem p_HavePAN3Ext : ActionRequires translationControlLocs (HavePAN3Ext ()) := by
  unfold HavePAN3Ext; c2_route
theorem Leaf.ArmFull.Functions.HavePAN3Ext (u : Unit) :
    ActionRequires translationControlLocs (HavePAN3Ext u) := by cases u; exact p_HavePAN3Ext

private theorem p_HaveS1PIExt : ActionRequires translationControlLocs (HaveS1PIExt ()) := by
  unfold HaveS1PIExt; c2_route
theorem Leaf.ArmFull.Functions.HaveS1PIExt (u : Unit) :
    ActionRequires translationControlLocs (HaveS1PIExt u) := by cases u; exact p_HaveS1PIExt

private theorem p_HaveSVE : ActionRequires translationControlLocs (HaveSVE ()) := by
  unfold HaveSVE; c2_route
theorem Leaf.ArmFull.Functions.HaveSVE (u : Unit) :
    ActionRequires translationControlLocs (HaveSVE u) := by cases u; exact p_HaveSVE

private theorem p_HaveSecureEL2Ext :
    ActionRequires translationControlLocs (HaveSecureEL2Ext ()) := by
  unfold HaveSecureEL2Ext; c2_route
theorem Leaf.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    ActionRequires translationControlLocs (HaveSecureEL2Ext u) := by
  cases u; exact p_HaveSecureEL2Ext

private theorem p_HaveTHExt : ActionRequires translationControlLocs (HaveTHExt ()) := by
  unfold HaveTHExt; c2_route
theorem Leaf.ArmFull.Functions.HaveTHExt (u : Unit) :
    ActionRequires translationControlLocs (HaveTHExt u) := by cases u; exact p_HaveTHExt

private theorem p_HaveTME : ActionRequires translationControlLocs (HaveTME ()) := by
  unfold HaveTME; c2_route
theorem Leaf.ArmFull.Functions.HaveTME (u : Unit) :
    ActionRequires translationControlLocs (HaveTME u) := by cases u; exact p_HaveTME

private theorem p_HaveTrapLoadStoreMultipleDeviceExt :
    ActionRequires translationControlLocs (HaveTrapLoadStoreMultipleDeviceExt ()) := by
  unfold HaveTrapLoadStoreMultipleDeviceExt; c2_route
theorem Leaf.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt (u : Unit) :
    ActionRequires translationControlLocs (HaveTrapLoadStoreMultipleDeviceExt u) := by
  cases u; exact p_HaveTrapLoadStoreMultipleDeviceExt

private theorem p_AArch64_HaveHPDExt :
    ActionRequires translationControlLocs (AArch64_HaveHPDExt ()) := by
  unfold AArch64_HaveHPDExt; c2_route
theorem Leaf.ArmFull.Functions.AArch64_HaveHPDExt (u : Unit) :
    ActionRequires translationControlLocs (AArch64_HaveHPDExt u) := by
  cases u; exact p_AArch64_HaveHPDExt

private theorem p_AArch64_HaveS1TG (tg : TGx) :
    ActionRequires translationControlLocs (AArch64_HaveS1TG tg) := by
  cases tg <;> exact closed.pure true
theorem Leaf.ArmFull.Functions.AArch64_HaveS1TG (tg : TGx) :
    ActionRequires translationControlLocs (AArch64_HaveS1TG tg) :=
  p_AArch64_HaveS1TG tg

private theorem p_impdef_tg0 :
    ActionRequires translationControlLocs (__IMPDEF_bits 2 "TG0 encoded granule size") := by
  change ActionRequires translationControlLocs
    (Sail.BitVec.castWidth <$> (do
      ArmFull.assert ((0 ≤b ((2 : Nat) -i 1)) && (((2 : Nat) -i 1) <b 2))
        "sail-inputs/09-impdefs.sail:776.53-776.54"
      let w__2 ← (( do readReg Register.__impdef_TG0 ) : SailM (BitVec 2) )
      pure (Sail.BitVec.castWidth (Sail.BitVec.extractLsb w__2
        (Sail.Int.toNatChecked ((2 : Nat) -i 1)) 0))))
  c2_route

private theorem p_impdef_tg1 :
    ActionRequires translationControlLocs (__IMPDEF_bits 2 "TG1 encoded granule size") := by
  change ActionRequires translationControlLocs
    (Sail.BitVec.castWidth <$> (do
      ArmFull.assert ((0 ≤b ((2 : Nat) -i 1)) && (((2 : Nat) -i 1) <b 2))
        "sail-inputs/09-impdefs.sail:779.53-779.54"
      let w__3 ← (( do readReg Register.__impdef_TG1 ) : SailM (BitVec 2) )
      pure (Sail.BitVec.castWidth (Sail.BitVec.extractLsb w__3
        (Sail.Int.toNatChecked ((2 : Nat) -i 1)) 0))))
  c2_route

private theorem p_AArch64_S1DecodeTG0 (tg0 : BitVec 2) :
    ActionRequires translationControlLocs (AArch64_S1DecodeTG0 tg0) := by
  unfold AArch64_S1DecodeTG0
  repeat' (first
    | exact p_impdef_tg0
    | c2_fast_step
    | rl_heads closed resolving c2_read
    | ev_known_i IsaWitness.Std.ArchFacts.C2a.Leaf
    | rl_prims closed resolving c2_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))
theorem Leaf.ArmFull.Functions.AArch64_S1DecodeTG0 (tg0 : BitVec 2) :
    ActionRequires translationControlLocs (AArch64_S1DecodeTG0 tg0) :=
  p_AArch64_S1DecodeTG0 tg0

private theorem p_AArch64_S1DecodeTG1 (tg1 : BitVec 2) :
    ActionRequires translationControlLocs (AArch64_S1DecodeTG1 tg1) := by
  unfold AArch64_S1DecodeTG1
  repeat' (first
    | exact p_impdef_tg1
    | c2_fast_step
    | rl_heads closed resolving c2_read
    | ev_known_i IsaWitness.Std.ArchFacts.C2a.Leaf
    | rl_prims closed resolving c2_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))
theorem Leaf.ArmFull.Functions.AArch64_S1DecodeTG1 (tg1 : BitVec 2) :
    ActionRequires translationControlLocs (AArch64_S1DecodeTG1 tg1) :=
  p_AArch64_S1DecodeTG1 tg1

private theorem p_IsSCTLR2EL2Enabled :
    ActionRequires translationControlLocs (IsSCTLR2EL2Enabled ()) := by
  unfold IsSCTLR2EL2Enabled; c2_route
theorem Leaf.ArmFull.Functions.IsSCTLR2EL2Enabled (u : Unit) :
    ActionRequires translationControlLocs (IsSCTLR2EL2Enabled u) := by
  cases u; exact p_IsSCTLR2EL2Enabled

private theorem p_IsTCR2EL1Enabled :
    ActionRequires translationControlLocs (IsTCR2EL1Enabled ()) := by
  unfold IsTCR2EL1Enabled; c2_route
theorem Leaf.ArmFull.Functions.IsTCR2EL1Enabled (u : Unit) :
    ActionRequires translationControlLocs (IsTCR2EL1Enabled u) := by
  cases u; exact p_IsTCR2EL1Enabled

private theorem p_IsTCR2EL2Enabled :
    ActionRequires translationControlLocs (IsTCR2EL2Enabled ()) := by
  unfold IsTCR2EL2Enabled; c2_route
theorem Leaf.ArmFull.Functions.IsTCR2EL2Enabled (u : Unit) :
    ActionRequires translationControlLocs (IsTCR2EL2Enabled u) := by
  cases u; exact p_IsTCR2EL2Enabled

theorem q_regime : ActionRequires translationControlLocs (TranslationRegime EL0) := by
  unfold TranslationRegime
  c2_route

theorem q_s1en (r : Regime) : ActionRequires translationControlLocs
    (AArch64_S1Enabled r AccessType.AccessType_GPR) :=
  by
  unfold AArch64_S1Enabled
  c2_route

theorem q_rme : ActionRequires translationControlLocs (HaveRME ()) := p_HaveRME

theorem q_tg (tg : TGx) : ActionRequires translationControlLocs (AArch64_HaveS1TG tg) :=
  p_AArch64_HaveS1TG tg

theorem q_poe (r : Regime) (nv : BitVec 1) : ActionRequires translationControlLocs
    (AArch64_S1E0POEnabled r nv) :=
  by
  unfold AArch64_S1E0POEnabled
  c2_route

theorem q_mintx (r : Regime) (a b : BitVec 1) (tg : TGx) : ActionRequires translationControlLocs
    (AArch64_S1MinTxSZ r a b tg) :=
  by
  unfold AArch64_S1MinTxSZ
  c2_route

theorem q_maxtx (tg : TGx) : ActionRequires translationControlLocs (AArch64_MaxTxSZ tg) := by
  unfold AArch64_MaxTxSZ
  c2_route

theorem q_resmair (b : BitVec 8) : ActionRequires translationControlLocs
    (S1ConstrainUnpredictableRESMAIR b true) :=
  by
  unfold S1ConstrainUnpredictableRESMAIR
  c2_route

theorem q_epd (r : Regime) (va : BitVec 64) : ActionRequires translationControlLocs
    (AArch64_S1EPD r va) :=
  by
  unfold AArch64_S1EPD
  c2_route

theorem q_ttbr (r : Regime) (va : BitVec 64) (h : Translate.isV1Regime r = true) :
    ActionRequires translationControlLocs (AArch64_S1TTBR r va) := by
  cases r <;> simp only [Translate.isV1Regime, Bool.false_eq_true] at h <;>
      (unfold AArch64_S1TTBR; c2_route)

theorem q_lpa : ActionRequires translationControlLocs (Have52BitPAExt ()) := by
  unfold Have52BitPAExt
  c2_route

theorem q_pamax : ActionRequires translationControlLocs (AArch64_PAMax ()) := by
  unfold AArch64_PAMax
  c2_route

theorem q_pasize (a : BitVec 1) (ps : BitVec 3) (tg : TGx) : ActionRequires translationControlLocs
    (AArch64_PhysicalAddressSize a ps tg) :=
  by
  unfold AArch64_PhysicalAddressSize
  c2_route

theorem q_dc (r : Regime) : ActionRequires translationControlLocs (AArch64_S1DCacheEnabled r) := by
  unfold AArch64_S1DCacheEnabled
  c2_route

theorem q_ic (r : Regime) : ActionRequires translationControlLocs (AArch64_S1ICacheEnabled r) := by
  unfold AArch64_S1ICacheEnabled
  c2_route

theorem q_impdef : ActionRequires translationControlLocs
    (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") :=
  closed.pure false

theorem q_nt (x : BitVec 64) : ActionRequires translationControlLocs (AArch64_BlocknTFaults 0#1 x)
    :=
  by
  unfold AArch64_BlocknTFaults
  c2_route

end IsaWitness.Std.ArchFacts.C2a

end
