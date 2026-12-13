/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs

public section

/-! [F] (D726) The register-offset SIMD/FP shift of v10 `Kit/LoadStore/SIMDFPRegister/Defs`,
verbatim: `registerShift` (definitions only, rule C7). The programs and models of
that v10 module stay in Core.P. -/
open ArmFull
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

@[expose]
def registerShift (size : VectorTransferSize) (scaled : Bool) : Nat :=
  if scaled then size.scale else 0

end IsaWitness.Std.LdstKit
