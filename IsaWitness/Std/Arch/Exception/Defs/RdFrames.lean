module
public import IsaWitness.Std.Arch.Exception.Internal.RdSplit

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.RdFrames` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.RdFrames`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The union of the read sets of the five field conditions (FieldCongr). -/
def cfg (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl, s.regs.bank_BitVec_64 .SCR_EL3, s.regs.bank_BitVec_32 .SCR,
   s.regs.bank_BitVec_64 .HCR_EL2, s.regs.bank_BitVec_64 .SCTLR_EL1, s.regs.bank_BitVec_64 .SCTLR_EL2,
   s.regs.bank_BitVec_64 .GCSCR_EL1, s.regs.bank_BitVec_64 .GCSCR_EL2, s.regs.bank_BitVec_64 .GCSCR_EL3)
def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

end IsaWitness.Std.Exception
