/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpeBranch
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Brbe

open ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.ModelIface.Arch.RuntimeBranch
set_option autoImplicit false
public section

/-- The profiling query may consume choices. A taken branch clears previous-address validity. -/
theorem spe (s : State) (off : Debug.Answers (StatisticalProfilingEnabled ()) s false)
    (target : BitVec 64) (kind : BranchType) (conditional taken : Bool) :
    ∃ t, (Call.profile (.speBranch target kind conditional taken)).run s = .ok () t ∧
      t.regs = (if taken then Register.SPESamplePreviousBranchAddressValid.set false s.regs
        else s.regs) ∧ t.mem = s.mem ∧ t.events = s.events := by
  change ∃ t, SPEBranch target kind conditional taken s = .ok () t ∧ _
  rw [Debug.Off.speBranch_spec s off]
  cases taken <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- A disallowed branch record clears the last-branch flag. -/
theorem brbe (s : State) (off : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false)
    (kind : BranchType) (conditional : Bool) (target : BitVec 64) :
    ∃ t, (Call.profile (.brbeBranch kind conditional target)).run s = .ok () t ∧
      t.regs = Register.__last_branch_valid.set false s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  obtain ⟨u,run,regs,mem,tags,events,_⟩ := Debug.Off.brbe_spec s off kind conditional target
  exact ⟨_,run,congrArg (Register.__last_branch_valid.set false) regs,mem,tags,events⟩

end
end IsaWitness.ModelIface.Arch.RuntimeBranch
