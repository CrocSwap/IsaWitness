module
public import IsaWitness.Std.Kit.Pilot.Driver
public import IsaWitness.Std.Base.Readiness

/-! Definitions of `IsaWitness.Std.Arch.Shadow.DebugLimit` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Shadow.DebugLimit`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
namespace IsaWitness.Std.Shadow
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
