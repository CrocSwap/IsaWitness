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

def esbProj2 (s : State) :=
  (s.regs.PSTATE.A, s.regs.FeatureImpl,
   s.regs.bank_BitVec_64 .SCR_EL3, s.regs.bank_BitVec_64 .HCR_EL2,
   s.regs.bank_BitVec_32 ._EDSCR, s.regs.bank_BitVec_64 .DCZID_EL0)

source_success_projection_frame pmu_esb :
  fun (ev : BitVec 16) => PMUEvent ev using esbProj2
source_success_projection_frame spePre_esb :
  fun (u : Unit) => SPEPreExecution u using esbProj2
source_success_projection_frame checkSS_esb :
  fun (u : Unit) => CheckSoftwareStep u using esbProj2
source_success_projection_frame checkPC_esb :
  fun (u : Unit) => AArch64_CheckPCAlignment u using esbProj2
source_success_projection_frame checkIll_esb :
  fun (u : Unit) => AArch64_CheckIllegalState u using esbProj2
source_success_projection_frame createAcc_esb :
  fun (u : Unit) => CreateAccDescIFetch u using esbProj2

end IsaWitness.ModelIface.Arch.S3ReachEsb
