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

def cfgProj2 (s : State) :=
  (s.regs.bank_BitVec_64 .MDSCR_EL1, s.regs.bank_BitVec_64 .PMUSERENR_EL0)

source_success_projection_frame pmu_cfg :
  fun (ev : BitVec 16) => PMUEvent ev using cfgProj2
source_success_projection_frame spePre_cfg :
  fun (u : Unit) => SPEPreExecution u using cfgProj2
source_success_projection_frame checkSS_cfg :
  fun (u : Unit) => CheckSoftwareStep u using cfgProj2
source_success_projection_frame checkPC_cfg :
  fun (u : Unit) => AArch64_CheckPCAlignment u using cfgProj2
source_success_projection_frame checkIll_cfg :
  fun (u : Unit) => AArch64_CheckIllegalState u using cfgProj2
source_success_projection_frame createAcc_cfg :
  fun (u : Unit) => CreateAccDescIFetch u using cfgProj2

end IsaWitness.ModelIface.Arch.S3ReachCfg
