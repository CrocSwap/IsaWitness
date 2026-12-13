/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single

@[expose] public section

/-!
# Keyed system-register table (v2.5)

The step interpretation of a `SysRow` (an MRS / MSR keyed by its packed selector) and the per-row L1 statement.
When `pre` holds, the access check passes: the program advances the check's draw sites, then moves the value
(MRS: `X[t] := get`, XZR discards; MSR: `put X[t]`, XZR reads 0). Otherwise the program is the opaque call, whose
trapping cases are exception-entry facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std
noncomputable section



end
end IsaWitness.Std
