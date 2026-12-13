/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2aClosure
public import IsaWitness.ModelIface.Step.Shims

/-!
# C2a, part 2: the stage-1 walk parameters of both in-scope regimes read only
    `translationControlLocs`

Kept apart from `C2aClosure` to bound the elaborator's memory.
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

theorem q_wp_EL10 (va : BitVec 64) : ActionRequires translationControlLocs
    (AArch64_GetS1TTWParams .Regime_EL10 SecurityState.SS_NonSecure va) :=
  by
  unfold AArch64_GetS1TTWParams
  c2_route

theorem q_wp_EL20 (va : BitVec 64) : ActionRequires translationControlLocs
    (AArch64_GetS1TTWParams .Regime_EL20 SecurityState.SS_NonSecure va) :=
  by
  unfold AArch64_GetS1TTWParams
  c2_route

end IsaWitness.Std.ArchFacts.C2a

end
