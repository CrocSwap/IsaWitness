/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.Branch.Core.Defs
public import IsaWitness.ModelIface.Core.P.Model.Agree

@[expose] public noncomputable section

/-! Register-dependent address and draw plans for a taken EL0 branch. -/
open ArmFull ArmFull.Functions Sail
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

def upperELSites (r : Regs) : List Nat :=
  if hasEL3 r then [490, 487, 488] else [487, 488]

def regimeSites (r : Regs) : List Nat :=
  (if hasEL3 r then upperELSites r else []) ++ hostSites r

def regimeAt (r : Regs) : BitVec 2 :=
  if hostAt r then EL2 else EL1

def effectiveSites (r : Regs) : List Nat :=
  [567, 568] ++ regimeSites r ++ upperELSites r ++ (if hostAt r then hostSites r else [])

def addressSites (r : Regs) : List Nat :=
  regimeSites r ++ upperELSites r ++ effectiveSites r

def usesTopByte (r : Regs) (target : BitVec 64) : Bool :=
  let host := hostAt r
  let upper := bit55 target
  let tcr := if host then Register.TCR_EL2.get r else Register.TCR_EL1.get r
  let tbi := if host then
      (if upper then _get_TCR_EL2_Type_TBI1 tcr else _get_TCR_EL2_Type_TBI0 tcr)
    else (if upper then _get_TCR_EL1_Type_TBI1 tcr else _get_TCR_EL1_Type_TBI0 tcr)
  let tbid := if host then
      (if upper then _get_TCR_EL2_Type_TBID1 tcr else _get_TCR_EL2_Type_TBID0 tcr)
    else (if upper then _get_TCR_EL1_Type_TBID1 tcr else _get_TCR_EL1_Type_TBID0 tcr)
  tbi == 1#1 && (!featureAt r .FEAT_PAuth || tbid == 0#1)

def normalizedAddress (r : Regs) (target : BitVec 64) : BitVec 64 :=
  if usesTopByte r target then
    if bit55 target then sign_extend (Sail.BitVec.extractLsb target 55 0) 64
    else Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb target 55 0) 64
  else target

def branchReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2]

private theorem target_frames (address : BitVec 64) :
    Footprint.Frames [.field ._PC, .field .__BranchTaken] (fun r =>
        { r with _PC := address, __BranchTaken := true }) := by
  intro r
  cases r
  rfl

private theorem hint_frames (kind : BranchType) :
    Footprint.Frames [.field .Branchtypetaken] (Register.Branchtypetaken.set kind) := by
  intro r
  cases r
  rfl

def writeTarget (address : BitVec 64) : Prog :=
  .setRegs (fun _ r => { r with _PC := address, __BranchTaken := true })
    [.field ._PC, .field .__BranchTaken] .done

def profileTarget (target address : BitVec 64) (kind : BranchType) (conditional : Bool) : Prog :=
  let next := testRegs (fun r => featureAt r .FEAT_SPE)
    (.call (fun _ => .profile (.speBranch target kind conditional true)) (fun _ =>
        writeTarget address))
    (writeTarget address)
  testRegs (fun r => featureAt r .FEAT_BRBE && recordsBranch kind)
    (.call (fun _ => .profile (.brbeBranch kind conditional address)) (fun _ => next)) next

def branchProg (target : BitVec 64) (kind : BranchType) (conditional : Bool) : Prog :=
  .setRegs (fun _ => Register.Branchtypetaken.set kind) [.field .Branchtypetaken] <|
    .skip addressSites <|
      .peek (fun r => normalizedAddress r target) (fun address =>
          profileTarget target address kind conditional)

end IsaWitness.Std.Forms.Branch
