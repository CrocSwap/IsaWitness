/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Branch.GcsPlan.Defs
public import IsaWitness.Std.Model.Agree

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.Forms.System.DsbBody

set_option autoImplicit false
set_option maxRecDepth 8192

def reads : List Loc := [.field .FeatureImpl, .field .TSTATE, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCRX_EL2] ++
  BtiStep.btiReads

def inTransaction (r : Regs) : Bool := featureAt r .FEAT_TME && (r.TSTATE.depth >b 0)

def extraSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_XS && hcrxAvailable r then el2Sites r else []

def effectiveNxs (r : Regs) : Bool :=
  featureAt r .FEAT_XS && hcrxAvailable r && el2At r &&
    (_get_HCRX_EL2_Type_FnXS (Register.HCRX_EL2.get r) == 1#1)

def barrier (domain : MBReqDomain) (types : MBReqTypes) (nxs : State → Bool) : Prog :=
  .call (fun s => .barrier (.Barrier_DSB { domain, types, nXS := nxs s })) (fun _ => .done)

def prog (alias : DSBAlias) (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes) : Prog :=
  match alias with
  | .DSBAlias_SSBB => .call (fun _ => .barrier (.Barrier_SSBB ())) (fun _ => .done)
  | .DSBAlias_PSSBB => .done
  | .DSBAlias_DSB =>
    .test (fun s => inTransaction s.regs) (.call (fun _ => .failDsbTransaction) (fun _ => .done))
      (if nxs then barrier domain types (fun _ => true)
       else .skip extraSites (barrier domain types (fun s => effectiveNxs s.regs)))

end IsaWitness.Std.Forms.System.DsbBody
