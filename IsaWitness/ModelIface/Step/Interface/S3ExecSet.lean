/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Step.Interface.Ready

@[expose] public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.ModelIface.Step.S3ExecSet
set_option autoImplicit false

/-- [F] (D903): Step-layer readiness-frame and `LocAlg` agreement facts for `Cycle.Proof.S3V2`. -/
class Facts : Prop where
  agree_of_disjoint : ∀ {ls fp : List Loc} {g : Regs → Regs}, Footprint.Frames fp g →
    (∀ k ∈ ls, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) →
    ∀ r : Regs, Agree ls r (g r)
  agreeAt_trans : ∀ {l : Loc} {a b c : Regs},
    UserView.LocAlg.AgreeAt l a b → UserView.LocAlg.AgreeAt l b c → UserView.LocAlg.AgreeAt l a c
  cycleExecReady_frames_value : ∀ (fp : Footprint) (g : Regs → Regs), Footprint.Frames fp g →
    ∀ (s : State),
      (∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp,
        UserView.LocAlg.overlap k l' = false) →
      BttNotReset (g s.regs) → CycleExecReady s → CycleExecReady { s with regs := g s.regs }

end IsaWitness.ModelIface.Step.S3ExecSet
