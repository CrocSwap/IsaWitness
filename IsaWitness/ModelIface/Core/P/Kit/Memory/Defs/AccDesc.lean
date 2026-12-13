/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.P.Base.Draw

@[expose] public noncomputable section

/-!
# The access descriptor of a general-purpose load or store

`CreateAccDescGPR` (the "kind" of every GPR memory access) is exactly: one oracle draw of a whole
`AccessDescriptor` at choice site 769, two reads of `PSTATE` (the model reads it twice), the model's
own sub-computations (security state, MPAM information, the
TME flag), and a pure record builder `accGPR`. Six fields of the result are the draw's (`cacheop`,
`cachetype`,
`modop`, `opscope`, `toplevel`, `varange`): the model never assigns them for a GPR access, so a step
theorem names them
as the draw (`Prog.choose 769 (.model .AccessDescriptor)`), never as constants.
-/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions


end IsaWitness.Std.Mem
