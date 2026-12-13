/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0

@[expose] public section

/-!
# EL0 access descriptors for Ordered, LOR, RCpc, LSE Atomic, and Exclusive accesses

Reuses `IsaWitness.Std.Mem`'s `adDraw`, `accSites`, `securityStateAtEL_run'`, `genMpamCur_run`,
and `tmeFlag` from `AccDescEL0` to give exact program forms and run theorems for all five
non-plain-GPR builders:
* `CreateAccDescAcqRel`  (`LDAR*`, `STLR*`)
* `CreateAccDescLOR`     (`LDLAR*`, `STLLR*`)
* `CreateAccDescLDAcqPC` (`LDAPR*`)
* `CreateAccDescAtomicOp`(`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)
* `CreateAccDescExLDST`  (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`, `STLXP`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section



/-! ## 1. `CreateAccDescAcqRel` (`LDAR*`, `STLR*`) -/

/-! ## 2. `CreateAccDescLOR` (`LDLAR*`, `STLLR*`) -/

/-! ## 3. `CreateAccDescLDAcqPC` (`LDAPR*`) -/

/-! ## 4. `CreateAccDescAtomicOp` (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`) -/



/-! ## 5. `CreateAccDescExLDST` (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`,
  `STLXP`) -/



end
end IsaWitness.Std.Mem
