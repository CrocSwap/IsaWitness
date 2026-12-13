/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkNoExplicit
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Loops
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Walk
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveWalkFacts
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveWalkFacts
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveWalkStages
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Translate.Loop.WalkLoopBodies IsaWitness.Std.Translate.Loop.WalkLoopLaws
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "wv3_s1t_leaf" : tactic => `(tactic| first
  | with_reducible exact wv3E_lift (s1Walk_wne _ _ _ _ _)
      (keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | with_reducible exact wv3E_swap _ _ _ _ _ _ _ ‹_›
  | with_reducible exact wv3E_occ _
  | with_reducible exact wv3E_assert _ _
  | with_reducible exact wv3E_readReg _
  | with_reducible exact wv3E_unknownBool _
  | with_reducible exact wv3E_unknownVec _ _
  | with_reducible exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents)
      (by ev_known S1WF)
  | exact wv3E_lift (s1Walk_wne _ _ _ _ _)
        (keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | exact wv3E_swap _ _ _ _ _ _ _ ‹_›
  | exact wv3E_occ _
  | exact wv3E_assert _ _
  | exact wv3E_readReg _
  | exact wv3E_unknownBool _
  | exact wv3E_unknownVec _ _
  | exact wv3E_liftSnapshot (by ev_known IsaWitness.Std.Leak.WalkEvents) (by ev_known S1WF))

macro "wv3_s1t_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact wv3E_pure _)
  | (ev_head ArmFull.SailME.throw; exact wv3E_early _)
  | (ev_head liftM; wv3_s1t_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [ite_eq_right Bool.false_ne_true]
      | (with_reducible refine wv3E_createTTEUpdate _ _ fun _ _ => ?_)
      | (refine wv3E_bind ?_ (fun _ => ?_)))
  | (ev_head ite; first
      | refine wv3E_ite _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine wv3E_ite _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine wv3E_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine wv3E_map _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

private theorem s1TranslateBody_wne (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    ScopedWalkQuietV3E WalkOff
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body .Regime_EL20 va aligned acc
         params mn mx state) :=
      by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  wv3_s1t_step

private theorem s1TranslateCond_wne (state : _) :
    ScopedWalkQuietV3E WalkOff
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition state) :=
      by
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition
  wv3_s1t_step

private theorem s1Translate_wne (f : FaultRecord) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) :
    ScopedWalkQuietV3 WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_source f .Regime_EL20 va aligned acc)]
  apply wv3E_run
  wv3_s1t_step
  all_goals first
    | exact wv3E_until _ _ _ s1TranslateCond_wne (s1TranslateBody_wne va aligned acc _ _ _) _
    | skip

end
