/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFetchDescFrame
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkStageTwoFrame
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Step.Shims
meta import Lean

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode.CacheWalk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem _root_.WalkKeepAuto.ArmFull.Functions.AArch64_S1Walk :
    prop_stmt% @ArmFull.Functions.AArch64_S1Walk @WalkKeep := by
  intro fault_in walkparams va regime accdesc N
  unfold ArmFull.Functions.AArch64_S1Walk
  repeat' (first
    | wk_abs_let_beta
    | rl_heads walkKeep_closed resolving (intro _ _ h; exact congrArg _ h)
    | exact walkKeep_w_gic_pending _
    | exact walkKeep_w_gic_active _
    | exact walkKeep_w_num_bp _
    | exact walkKeep_w_num_wp _
    | exact walkKeep_w_num_ctx_bp _
    | exact walkKeep_w_gicc_ctlr _
    | exact walkKeep_w_igp _
    | exact walkKeep_range _ _ _
    | exact walkKeep_pick _ _
    | exact walkKeep_memRead _
    | ev_known_i WalkKeepAuto
    | rl_prims walkKeep_closed resolving (intro _ _ h; exact congrArg _ h)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

end IsaWitness.Std.UserView.Decode.CacheWalk
end
