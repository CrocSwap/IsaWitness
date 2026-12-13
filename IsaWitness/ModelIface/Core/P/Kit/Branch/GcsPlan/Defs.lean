/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.P.Kit.Branch.Address.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubImm.Core.Defs

@[expose] public noncomputable section

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false






def gcsPushSites (r : Regs) : List Nat :=
  if gcsSelected r && !blockedAtEL3 r then
    el2Sites r ++ (if el2ChecksGcs r && hcrxAvailable r then el2Sites r else [])
  else []


/-- Register footprint of the EL0 GCS record gate and its choice plan. -/
def gcsGateReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .HCRX_EL2, .bBitVec_64 .GCSCRE0_EL1]

def gcsPushGuard : SailM Bool := do
  if ← HaveGCS () then
    let p ← readReg Register.PSTATE
    GCSPCREnabled p.EL
  else pure false

end IsaWitness.Std.Forms.Branch
