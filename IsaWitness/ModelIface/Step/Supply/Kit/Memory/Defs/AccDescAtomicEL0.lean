/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Mem
noncomputable section
/-! ## 2. `CreateAccDescLOR` (`LDLAR*`, `STLLR*`) -/

/-! ## 3. `CreateAccDescLDAcqPC` (`LDAPR*`) -/

/-! ## 4. `CreateAccDescAtomicOp` (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`) -/

end
end IsaWitness.Std.Mem
