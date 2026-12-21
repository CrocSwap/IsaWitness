/- Roots for the exception-entry Branchtypetaken lemma: BranchTo after its Hint_Branch, and p5R
  before its BranchTo. -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Post5Split

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
noncomputable section

/-- BranchTo after Hint_Branch (literal tail). -/
def branchToRest {k_N : Nat} (target : BitVec k_N) (branch_type : BranchType) (branch_conditional :
  Bool) :
    SailM Unit := do
  if (((Sail.BitVec.length target) == 32) : Bool)
  then
    (do
      let w__0 ← (( do (UsingAArch32 ()) ) : SailM Bool )
      ArmFull.assert w__0 "sail-inputs/03-v8_base.sail:6804.29-6804.30"
      writeReg Register._PC (Sail.BitVec.zeroExtend target 64))
  else
    (do
      let w__2 ← (( do
        if ((((Sail.BitVec.length target) == 64) : Bool) : Bool)
        then
          (do
            let w__1 ← (( do (UsingAArch32 ()) ) : SailM Bool )
            (pure (((! w__1) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__2 "sail-inputs/03-v8_base.sail:6807.50-6807.51"
      let w__3 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let target_vaddress ← (( do
        (AArch64_BranchAddr (Sail.BitVec.extractLsb target 63 0) w__3.EL) ) : SailM (BitVec 64) )
      let w__5 ← (( do
        (pure ((← do
              (HaveBRBExt ())) && (((BEq.beq branch_type BranchType.BranchType_DIR) || ((BEq.beq
                branch_type
                  BranchType.BranchType_INDIR) || ((BEq.beq branch_type
                    BranchType.BranchType_DIRCALL) || ((BEq.beq
                      branch_type BranchType.BranchType_INDCALL) || (BEq.beq branch_type
                        BranchType.BranchType_RET))))) : Bool)))
        ) : SailM Bool )
      if (w__5 : Bool)
      then
        (do
          (BRBEBranch branch_type branch_conditional target_vaddress))
      else (pure (()))
      let branch_taken : Bool := true
      let w__6 ← (( do (HaveStatisticalProfiling ()) ) : SailM Bool )
      if (w__6 : Bool)
      then
        (do
          (SPEBranch target branch_type branch_conditional branch_taken))
      else (pure (()))
      let _ : Unit := (sail_branch_announce 64 target_vaddress)
      writeReg Register._PC target_vaddress)
  writeReg Register.__BranchTaken true

end
end IsaWitness.Std.UserView
