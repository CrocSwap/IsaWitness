/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready
import IsaWitness.ModelIface.Step.Cycle.Internal.RetTargetKeep

public section

/-! [X] (tworun, D2122 E-ret) `StepReady` survives `ret`'s branch target write (`_PC := a`,
`__BranchTaken := true`). Proved by `Step.Cycle.Internal.RetTargetKeep` in the `RetWriteKeep`
style: the readiness queries do not read these fields. -/
set_option autoImplicit false

namespace IsaWitness.Export.RetTargetKeep
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem stepReady_pcWrite (s : State) (a : BitVec 64) (h : StepReady s) :
    StepReady { s with regs := { s.regs with _PC := a, __BranchTaken := true } } :=
  IsaWitness.Std.UserView.RetTargetKeep.stepReady_pcWrite s a h

end IsaWitness.Export.RetTargetKeep
