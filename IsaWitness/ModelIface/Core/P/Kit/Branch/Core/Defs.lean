/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.P.Model.Run

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false

/-- The five branch kinds recorded by the taken-branch BRBE hook. -/
def recordsBranch (kind : BranchType) : Bool :=
  (kind == .BranchType_DIR) || ((kind == .BranchType_INDIR) ||
    ((kind == .BranchType_DIRCALL) || ((kind == .BranchType_INDCALL) || (kind == .BranchType_RET))))

/-- Effects after address normalization. BRBE records the normalized target, while SPE
receives the original target. The feature check before SPE uses the state after BRBE. -/
noncomputable def takenTail (target address : BitVec 64) (kind : BranchType)
    (conditional : Bool) : SailM Unit := do
  let s ← get
  if featureAt s.regs .FEAT_BRBE && recordsBranch kind then
    (Call.profile (.brbeBranch kind conditional address)).run
  let s ← get
  if featureAt s.regs .FEAT_SPE then
    (Call.profile (.speBranch target kind conditional true)).run
  writeReg Register._PC address
  writeReg Register.__BranchTaken true

/-- The taken AArch64 EL0 branch, with the exact address normalization and draw advances. -/
noncomputable def takenBranch (target : BitVec 64) (kind : BranchType)
    (conditional : Bool) : SailM Unit := fun s =>
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  let (address, addressed) := Regime.branchAddr0 target hinted
  takenTail target address kind conditional addressed

end IsaWitness.Std.Forms.Branch
