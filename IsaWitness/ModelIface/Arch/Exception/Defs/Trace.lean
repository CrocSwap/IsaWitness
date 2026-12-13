module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Exception.Defs.Head5
public import IsaWitness.ModelIface.Arch.Exception.Defs.Only
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Trace` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Trace`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

def pst (s : State) : ProcState := s.regs.PSTATE
/-- What the receipt reads at the end: PSTATE.{EL, nRW, SP} and the ELR / SPSR banks. -/
def pV (s : State) := (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.PSTATE.SP,
  s.regs.bank_BitVec_64 .ELR_EL1, s.regs.bank_BitVec_64 .ELR_EL2, s.regs.bank_BitVec_64 .ELR_EL3,
  s.regs.bank_BitVec_64 .SPSR_EL1, s.regs.bank_BitVec_64 .SPSR_EL2, s.regs.bank_BitVec_64 .SPSR_EL3)

end IsaWitness.Std.Exception
