/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.RdFrames` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-- The union of the read sets of the five field conditions (FieldCongr). -/
def cfg (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl, s.regs.bank_BitVec_64 .SCR_EL3,
      s.regs.bank_BitVec_32 .SCR,
   s.regs.bank_BitVec_64 .HCR_EL2, s.regs.bank_BitVec_64 .SCTLR_EL1, s.regs.bank_BitVec_64
       .SCTLR_EL2,
   s.regs.bank_BitVec_64 .GCSCR_EL1, s.regs.bank_BitVec_64 .GCSCR_EL2, s.regs.bank_BitVec_64
       .GCSCR_EL3)

def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

end IsaWitness.Std.Exception
