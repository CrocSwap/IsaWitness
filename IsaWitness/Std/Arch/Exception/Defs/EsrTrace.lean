module
public import IsaWitness.Std.Arch.Exception.Defs.EntrySegment
public import IsaWitness.Std.Arch.Exception.Defs.Trace
public import IsaWitness.Std.Arch.Exception.Internal.EsrVal
public import IsaWitness.Std.Arch.Exception.Internal.EcCongr
public import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EsrTrace` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EsrTrace`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- What `AArch64_ExceptionClass` reads. -/
def ecRead (s : State) := (s.regs.PSTATE, s.regs.FeatureImpl, s.regs.__ThisInstrEnc)

def esrB (s : State) := (s.regs.bank_BitVec_64 .ESR_EL1, s.regs.bank_BitVec_64 .ESR_EL2, s.regs.bank_BitVec_64 .ESR_EL3)
end IsaWitness.Std.Exception
