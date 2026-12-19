/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelQuery
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelQuery
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
    IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000
set_option Elab.async false
scoped macro "level_route" : tactic => `(tactic| repeat'
  first
  | (ev_head ELUsingAArch32; apply keepUsing; decide)
  | (ev_head ite; simp (config := { decide := true }) only [ite_true, ite_false, Bool.false_eq_true,
                                                            ↓reduceIte])
  | rl_heads Keep.closed resolving wk_reg
  | ev_known_i IsaWitness.Std.Leak.AtEL.Known
  | rl_prims Keep.closed resolving wk_reg
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))
public theorem Known.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    Keep (_root_.ArmFull.Functions.IsFeatureImplemented f) := by
  rw [Keep.iff]
  exact of_eq level _ fun v s => by rw [feature_run, feature_run]; rfl

public theorem Known.ArmFull.Functions.HaveEL (el : BitVec 2) :
    Keep (_root_.ArmFull.Functions.HaveEL el) := by
  rw [Keep.iff]
  exact of_eq level _ fun v s => by rw [Regime.haveEL_run, Regime.haveEL_run]; rfl

public theorem Known.ArmFull.Functions.undefined_S1TTWParams (l : ChoiceLabel) (u : Unit) :
    Keep (_root_.ArmFull.Functions.undefined_S1TTWParams l u) := by
  rw [Keep.iff]
  exact of_eq level _ fun _ _ => rfl
public theorem Known.ArmFull.Functions.EL2Enabled (u : Unit) : Keep
    (_root_.ArmFull.Functions.EL2Enabled u) :=
  by
  unfold _root_.ArmFull.Functions.EL2Enabled
  level_route

end IsaWitness.Std.Leak.AtEL
