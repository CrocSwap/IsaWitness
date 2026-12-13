/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S5
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S5EndOfInstr

public section

/-! [X] (D774/D782, Release input) The signed S5 statement, proved by the Step port
(`Step.Cycle.Internal.S5EndOfInstr.s5_endOfInstruction_holds`) over the fact classes that proof
    takes:
`ModelFacts.Model.Regime.Facts` (closed instance in `Core.Export.ModelFacts`), `Step.StepFacts` and
`Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts` (the Arch/Step layer below; Release keeps them as
named hypotheses until closed instances land). Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S5
variable [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]

theorem s5_endOfInstruction : IsaWitness.Std.Cycle.Proof.s5_endOfInstruction_stmt :=
  IsaWitness.Std.Cycle.Proof.s5_endOfInstruction_holds

end IsaWitness.Export.S5
