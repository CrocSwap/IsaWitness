/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.P.Model.BtiStep

@[expose] public noncomputable section

-- CORE: the effects of a `BtiStep` specification follow from the effects of its execute program.
/-!
# Effects of `BtiStep` specifications (schema v2.3.1b)

A `BtiStep.spec` adds to the family's execute program the decode prefix (the `SEE` write and the
decode's unused
draws) and, with FEAT_BTI, the branch-target check. `BtiStep.effects` builds the `FormEffects` of
the specification
from the effects of the execute program alone: its writes plus `SEE`, its calls plus the
branch-target exception, its
choices, and its raise flag.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.BtiStep

variable {F : Type}


end IsaWitness.Std.BtiStep
