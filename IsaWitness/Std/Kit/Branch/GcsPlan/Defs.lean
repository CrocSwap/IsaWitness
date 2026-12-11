/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Branch.Address.Defs
public import IsaWitness.Std.Kit.AddSubImm.Core.Defs

@[expose] public section

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

def pcrSelected (r : Regs) : Bool :=
  _get_GCSCRE0_EL1_Type_PCRSEL (Register.GCSCRE0_EL1.get r) == 1#1

def gcsSelected (r : Regs) : Bool := featureAt r .FEAT_GCS && pcrSelected r

def blockedAtEL3 (r : Regs) : Bool :=
  hasEL3 r && (_get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get r) == 0#1)

def hcrxAvailable (r : Regs) : Bool :=
  featureAt r .FEAT_HCX &&
    !(hasEL3 r && (_get_SCR_EL3_Type_HXEn (Register.SCR_EL3.get r) == 0#1))

def el2ChecksGcs (r : Regs) : Bool := el2At r && !hostBits r

def gcsPushSites (r : Regs) : List Nat :=
  if gcsSelected r && !blockedAtEL3 r then
    el2Sites r ++ (if el2ChecksGcs r && hcrxAvailable r then el2Sites r else [])
  else []

def gcsPushAt (r : Regs) : Bool :=
  gcsSelected r && !blockedAtEL3 r &&
    (!el2ChecksGcs r ||
      (hcrxAvailable r && !(_get_HCRX_EL2_Type_GCSEn (Register.HCRX_EL2.get r) == 0#1)))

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
