module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchPc
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Exception.Defs.Drive
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.PcTrace` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.PcTrace`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def vbarB (s : State) := (s.regs.bank_BitVec_64 .VBAR_EL1, s.regs.bank_BitVec_64 .VBAR_EL2,
    s.regs.bank_BitVec_64 .VBAR_EL3)
def elB (s : State) := s.regs.PSTATE.EL

end IsaWitness.Std.Exception
