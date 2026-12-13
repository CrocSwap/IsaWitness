/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Shadow.DebugLimit.Defs` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Shadow
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
set_option autoImplicit false
/-- The limit computation at the head of `C27cEnsureDebugConfig`, as the model writes it. -/
def c27cLimit : SailM Nat := do
  let w__2 ← (( do
    if ((← do
         (Havev8p9Debug ())) : Bool)
    then
      (do
        let w__1 ← (( do (HaveAArch32EL EL1) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  pure (if (w__2 : Bool) then 64 else 16)

end IsaWitness.Std.Shadow
