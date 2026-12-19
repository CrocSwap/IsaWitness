/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1Walk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1Translate
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.S1WalkFrames
import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# Walk Congruence (b) W5 — Stage-1 Translate Congruence

Ports `Leak/Walk/S1Translate.lean` to `WalkCongrOn WalkOff (AArch64_S1Translate ...)` for
single-run register congruence at the EL2&0 regime.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Translate.Loop.StageLoopBodies
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

theorem WalkCongrLeaf.impdefEffectiveShareability :
    WalkCongr (__IMPDEF_boolean "Apply effective shareability at stage 1") := by
  simp only [ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.ImpDefBool, String.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true]
  walk_congr_step

macro "walk_scoped_leaf" : tactic => `(tactic| first
  | (ev_head AArch64_S1Walk; first
      | exact congrS1Walk _ _ _ _ _
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1Walk _ _ _ _ _ _))
  | (ev_head AArch64_S1HasAlignmentFault; first
      | exact congrToOn
          (WalkCongrLeaf.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.AArch64_S1HasAlignmentFault _ _ _ _))
  | (ev_head AArch64_MemSwapTableDesc; first
      | exact walkCongrSwapDescriptor _ _ _ _ _ _ _
      | exact keepsWalkSwap _ _ _ _ _ _ _)
  | (ev_head CreateAccDescTTEUpdate; first
      | exact congrToOn (congrUpdateAccessDescriptor _)
      | exact keepsOfFrame (S1WF.ArmFull.Functions.CreateAccDescTTEUpdate _))
  | (ev_head ArmFull.occLabel; first
      | exact congrToOn (congrOccLabel _)
      | exact keepsOfFrame (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.assert; first
      | exact congrToOn (congrAssert _ _)
      | exact keepsAssert _ _)
  | (ev_head ArmFull.readReg; first
      | exact congrToOn (congrBankBool _ rfl)
      | exact congrToOn (congrBank64 _ rfl)
      | exact congrToOn (congrBank128 _ rfl)
      | exact congrToOn (congrBank32 _ rfl)
      | exact congrToOn (congrBank2 _ rfl)
      | exact congrToOn (congrBankInt _ rfl)
      | exact congrToOn (congrBankSignal _ rfl)
      | exact keepsReadReg _)
  | (ev_head __IMPDEF_boolean; first
      | exact congrToOn WalkCongrLeaf.impdefEffectiveShareability
      | exact keepsOfFrame (S1WF.ArmFull.Functions.__IMPDEF_boolean _))
  | (ev_head ArmFull.undefined_bool_at; first
      | exact congrToOn (congrUnknownBool _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bool_at _ _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact congrToOn (congrUnknownVector _ _)
      | exact keepsOfFrame (S1WF.ArmFull.undefined_bitvector_at _ _))
  | exact congrToOn (by ev_known_i WalkCongrLeaf)
  | exact congrToOn (by ev_known_i WalkCongrOracleLeaf)
  | exact keepsOfFrame (by ev_known_i S1WF))

macro "walk_scoped_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact walkScopedPureE _)
  | (ev_head ArmFull.SailME.throw; exact walkScopedEarlyE _)
  | (ev_head liftM; refine walkScopedLiftE ?_ ?_ <;> walk_scoped_leaf)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | rw [ite_eq_right Bool.false_ne_true]
      | refine walkScopedBindE ?_ (fun _ => ?_))
  | (ev_head sailUntilFuelM; refine walkScopedUntilE _ _ _ ?_ ?_ _ <;> intro _ <;> first
      | exact walkScopedS1TranslateCondition _
      | exact walkScopedS1TranslateBody _ _ _ _ _ _ _)
  | (ev_head ite; first
      | refine walkScopedIteE _ (fun h => absurd h (by decide)) (fun _ => ?_)
      | refine walkScopedIteE _ (fun _ => ?_) (fun h => absurd h (by decide))
      | refine walkScopedIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine walkScopedMapE _ ?_)
  | (ev_head dite; split)
  | ev_casesOn
  | ev_cases)

theorem walkScopedS1TranslateBody (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (mn mx : Int) (state : _) :
    WalkScopedE WalkOff (s1_loop0_body .Regime_EL20 va aligned acc params mn mx state) := by
  unfold s1_loop0_body
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  walk_scoped_step

theorem walkScopedS1TranslateCondition (state : _) :
    WalkScopedE WalkOff (s1_loop0_condition state) := by
  unfold s1_loop0_condition
  walk_scoped_step

theorem congrS1Translate (f : FaultRecord) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) :
    WalkCongrOn WalkOff (AArch64_S1Translate f .Regime_EL20 va aligned acc) := by
  rw [show AArch64_S1Translate f .Regime_EL20 va aligned acc = _ from
    funext (s1_source f .Regime_EL20 va aligned acc)]
  apply walkScopedRunE
  walk_scoped_step
  all_goals first
    | exact walkScopedUntilE _ _ _ (fun a => walkScopedS1TranslateCondition a)
        (fun a => walkScopedS1TranslateBody _ _ _ _ _ _ a) _
    | skip

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
