/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3ReachCfg
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def cfgProj (s : State) :=
  (s.regs.bank_BitVec_64 .MDSCR_EL1, s.regs.bank_BitVec_64 .PMUSERENR_EL0,
   s.regs.bank_BitVec_32 .EDESR, s.regs.Branchtypetaken)

source_success_projection_frame halted_cfg :
  fun (u : Unit) => Halted u using cfgProj
source_success_projection_frame edscrWrite_cfg :
  fun (v : BitVec 32) => EDSCR_write v using cfgProj
source_success_projection_frame thisInstrAddr_cfg :
  fun (_u : Unit) => ThisInstrAddr 64 using cfgProj
source_success_projection_frame tpi_cfg :
  fun (req : InterruptReq) => TakePendingInterrupts req using cfgProj

end IsaWitness.ModelIface.Arch.S3ReachCfg
