/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1TranslateQueries2
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1TranslateQueries
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Start
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.MPAM
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.WalkState
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1WalkQueries
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LeafAttributes
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1Walk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1Loops
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! Paired, walk-off-scoped `AArch64_S1Translate` at the EL2&0 regime (C6-WALK). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Translate.Loop.StageLoopBodies
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem keepsReadReg {α : Type} (reg : RegisterRef Regs α) :
    KeepsScope WalkOff (ArmFull.readReg reg : SailM α) := by
  intro s t a off ran
  have frame : t = s := by
    simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Bind.bind] at ran
    first
    | (cases ran; rfl)
    | (injection ran with _ h; exact h.symm)
  exact frame ▸ off

theorem C6WalkQueryLeaf.impdefEffectiveShareability :
    Checked (__IMPDEF_boolean "Apply effective shareability at stage 1") := by
  simp only [ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.ImpDefBool, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_query_step

example (a : S1TTWParams) (b : Regime) (c : VARange) (d : PASpace) (e : BitVec 128) :
    Preserves walkSnapshot (AArch64_S1OutputMECID a b c d e) := by ev_known_i S1WF

theorem keepsOfFrame {α : Type} {m : SailM α} (frame : Preserves walkSnapshot m) :
    KeepsScope WalkOff m :=
  fun off actual => off.keep (success_projection walkSnapshot _ frame _ _ _ actual)

macro "scoped_leaf" : tactic => `(tactic| first
  | (ev_head AArch64_S1Walk; first
      | exact checkedS1Walk _ _ _ _ _
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | (ev_head AArch64_S1HasAlignmentFault; first
      | exact checkedToScoped
          (C6WalkQueryLeaf.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _))
  | (ev_head AArch64_MemSwapTableDesc; first
      | exact walkSwapDescriptor _ _ _ _ _ _ _
      | exact keepsWalkSwap _ _ _ _ _ _ _)
  | (ev_head CreateAccDescTTEUpdate; first
      | exact checkedToScoped (checkedUpdateAccessDescriptor _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate _))
  | (ev_head ArmFull.occLabel; first
      | exact checkedToScoped (pairedOccLabel _)
      | exact keepsOfFrame (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.assert; first
      | exact checkedToScoped (checkedAssert _ _)
      | exact keepsAssert _ _)
  | (ev_head ArmFull.readReg; first
      | exact checkedToScoped checkedTlbEnabled
      | exact checkedToScoped (checkedBank64 _ (by decide) (by decide) (by decide) (by decide))
      | exact checkedToScoped (checkedRegRead _ (fun h => (congrArg _ h).symm))
      | exact keepsReadReg _)
  | (ev_head __IMPDEF_boolean; first
      | exact checkedToScoped C6WalkQueryLeaf.impdefEffectiveShareability
      | exact keepsOfFrame (S1WF.ArmFull.Functions.__IMPDEF_boolean _))
  | (ev_head ArmFull.undefined_bool_at; first
      | exact checkedToScoped (checkedUnknownBool _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bool_at _ _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact checkedToScoped (checkedUnknownVector _ _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at _ _))
  | exact checkedToScoped (by ev_known_i C6WalkQueryLeaf)
  | exact checkedToScoped (by ev_known_i C6WalkOracleLeaf)
  | exact keepsOfFrame (by ev_known_i S1WF))

macro "scoped_walk_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact scopedPureE _)
  | (ev_head ArmFull.SailME.throw; exact scopedEarlyE _)
  | (ev_head liftM; refine scopedLiftE ?_ ?_ <;> scoped_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [if_neg Bool.false_ne_true]
      | refine scopedBindE ?_ (fun _ => ?_))
  | (ev_head sailUntilFuelM; refine scopedUntilE _ _ _ ?_ ?_ _ <;> intro _ <;> first
      | exact scopedS1TranslateCondition _
      | exact scopedS1TranslateBody _ _ _ _ _ _ _)
  | (ev_head ite; first
      | refine scopedIteE _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine scopedIteE _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine scopedIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine scopedMapE _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

theorem scopedS1TranslateBody (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    ScopedE WalkOff (s1_loop0_body .Regime_EL20 va aligned acc params mn mx state) := by
  unfold s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  scoped_walk_step

theorem scopedS1TranslateCondition (state : _) :
    ScopedE WalkOff (s1_loop0_condition state) := by
  unfold s1_loop0_condition
  scoped_walk_step

theorem scopedS1Translate (f : FaultRecord) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) :
    ScopedChecked WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (s1_source f .Regime_EL20 va aligned acc)]
  apply scopedRunE
  scoped_walk_step
  all_goals first
    | exact scopedUntilE _ _ _ (fun a => scopedS1TranslateCondition a)
        (fun a => scopedS1TranslateBody _ _ _ _ _ _ a) _
    | skip

example (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor) (params : S1TTWParams)
    (mn mx : Int)
    (init : _) :
    ScopedE WalkOff (sailUntilFuelM 1048576 s1_loop0_condition init
      (s1_loop0_body .Regime_EL20 va aligned acc params mn mx)) :=
  scopedUntilE 1048576 _ _ (fun a => scopedS1TranslateCondition a)
    (fun a => scopedS1TranslateBody va aligned acc params mn mx a) init
end
