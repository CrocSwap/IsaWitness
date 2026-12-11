module
public import IsaWitness.Std.Arch.Exception.Internal.Stmts
public import IsaWitness.Std.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Exception.Ec` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Ec`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- **E5 v2 (statement).** For an AArch64 source below the target level and an A64 / A32 (not T16) encoding,
`AArch64_ExceptionClass` returns the table's class and IL = 1. -/
def ExceptionClassLowerV2 : Prop :=
  ∀ (e : Exception) (ec : Nat) (el : BitVec 2) (s : State), ecLower e = some ec →
    s.regs.PSTATE.EL.toNat < el.toNat → Query (UsingAArch32 ()) s false →
    s.regs.«__ThisInstrEnc» ≠ .__T16 →
    QueryD (AArch64_ExceptionClass e el) s ((ec : Int), 1#1)

end IsaWitness.Std.Exception
