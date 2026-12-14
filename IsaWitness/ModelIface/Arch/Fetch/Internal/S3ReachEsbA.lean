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

namespace IsaWitness.ModelIface.Arch.S3ReachEsb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def esbProjNoEdscr (s : State) :=
  (s.regs.PSTATE.A, s.regs.FeatureImpl,
   s.regs.bank_BitVec_64 .SCR_EL3, s.regs.bank_BitVec_64 .HCR_EL2,
   s.regs.bank_BitVec_32 .EDESR, s.regs.Branchtypetaken)

def esbProj (s : State) :=
  (esbProjNoEdscr s, s.regs.bank_BitVec_32 ._EDSCR)

source_success_projection_frame halted_esb :
  fun (u : Unit) => Halted u using esbProj
source_success_projection_frame edscrWrite_esbNoEdscr :
  fun (v : BitVec 32) => EDSCR_write v using esbProjNoEdscr
source_success_projection_frame thisInstrAddr_esb :
  fun (_u : Unit) => ThisInstrAddr 64 using esbProj

end IsaWitness.ModelIface.Arch.S3ReachEsb
