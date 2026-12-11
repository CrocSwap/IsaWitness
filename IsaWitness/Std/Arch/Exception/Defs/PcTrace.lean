module
public import IsaWitness.Std.Arch.Exception.Defs.EntrySegment
public import IsaWitness.Std.Arch.Exception.Internal.BranchPc
public import IsaWitness.Std.Arch.Exception.Internal.EntryCuts
public import IsaWitness.Std.Arch.Exception.Internal.Post5Reads
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Arch.Exception.Defs.Drive
public import IsaWitness.Std.Kit.Tools.ReadCongr

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.PcTrace` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.PcTrace`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def vbarB (s : State) := (s.regs.bank_BitVec_64 .VBAR_EL1, s.regs.bank_BitVec_64 .VBAR_EL2, s.regs.bank_BitVec_64 .VBAR_EL3)
def elB (s : State) := s.regs.PSTATE.EL

end IsaWitness.Std.Exception
