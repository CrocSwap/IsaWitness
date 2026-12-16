/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6WalkX.Stages
@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Leak.WalkLoopBodies
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "wx_s1t_leaf" : tactic => `(tactic| first
  | with_reducible exact wxE_lift (s1Walk_wnx _ _ _ _ _) (keepsOfFrame
      (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | with_reducible exact wxE_swap _ _ _ _ _ _ _ ‹_›
  | with_reducible exact wxE_occ _
  | with_reducible exact wxE_assert _ _
  | with_reducible exact wxE_readReg _
  | with_reducible exact wxE_unknownBool _
  | with_reducible exact wxE_unknownVec _ _
  | with_reducible exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by
      ev_known_i S1WF)
  | exact wxE_lift (s1Walk_wnx _ _ _ _ _) (keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _
      _ _ _ _ _))
  | exact wxE_swap _ _ _ _ _ _ _ ‹_›
  | exact wxE_occ _
  | exact wxE_assert _ _
  | exact wxE_readReg _
  | exact wxE_unknownBool _
  | exact wxE_unknownVec _ _
  | exact wxE_liftSnapshot (by ev_known_i IsaWitness.Std.Leak.WalkEvents) (by ev_known_i S1WF))

macro "wx_s1t_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact wxE_pure _)
  | (ev_head ArmFull.SailME.throw; exact wxE_early _)
  | (ev_head liftM; wx_s1t_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [ite_eq_right Bool.false_ne_true]
      | (with_reducible refine wxE_createTTEUpdate _ _ fun _ _ => ?_)
      | (refine wxE_bind ?_ (fun _ => ?_)))
  | (ev_head ite; first
      | refine wxE_ite _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine wxE_ite _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine wxE_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine wxE_map _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

theorem s1TranslateBody_wnx (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    ScopedWalkQuietXE WalkOff (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
        .Regime_EL20 va aligned acc params mn mx state) := by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  wx_s1t_step

theorem s1TranslateCond_wnx (state : _) :
    ScopedWalkQuietXE WalkOff (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition
        state) := by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition
  wx_s1t_step

theorem s1Translate_wnx (f : FaultRecord) (va : BitVec 64) (aligned : Bool) (acc :
    AccessDescriptor) :
    ScopedWalkQuietX WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_source f .Regime_EL20 va aligned acc)]
  apply wxE_run
  wx_s1t_step
  all_goals first
    | exact wxE_until _ _ _ s1TranslateCond_wnx (s1TranslateBody_wnx va aligned acc _ _ _) _
    | skip

end
