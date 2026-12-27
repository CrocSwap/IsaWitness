/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.StructureRead
public import IsaWitness.Release.Export.EffectsTerminal
public import IsaWitness.Cycle.Export.UserSimdStructL5AP6
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.BranchTail
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.CensusFaultDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorCallsDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorOrderComb
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ErrorQuietWrites
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.ProfileOrderDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Faults.StructureStoreExit
public import IsaWitness.Cycle.Export.UserFaultOrder
public import IsaWitness.Release.Export.Proof.Faults.ErrorQuietSets
public import IsaWitness.Release.Export.SveEsr
public import IsaWitness.Release.Export.Retry
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining

open IsaWitness.Std.LdstKit IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
open IsaWitness.Release.Export.UserAccess IsaWitness.Release.Export.Access

def splitLoop (acc : AccessDescriptor) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.transferLoopProg 2 true (.lane .double ⟨0, by decide⟩)
    0 0xff8#64 acc (IsaWitness.Forms.Impl.LdstKit.structureExitProg 1#5 none 0xff8#64)

theorem ld2_order {W : Footprint} {x s t : State} {acc : AccessDescriptor}
    {e : Sail.Error exception} (back : DataMemoryBacked x) (mem : Mem.Store.MemPremises x)
    (hi : ExecInvW W x s) (q : ReadQ s 8 acc)
    (changed : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0)
    (err : (splitLoop acc).run s = .error e t) :
    ∃ (b : BitVec 64) (u v : State),
      Mem_read 0xff8#64 8 acc s = .ok b u ∧ u.regs = s.regs ∧
      (SimdReg.writeV 0 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 0 128 s.regs) b)).run u = .ok () v ∧
      Mem_read 0x1000#64 8 acc v = .error e t := by
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hp := leaves.memReadPremise_of_readQ_any (va := 0xff8#64) back mem hi q
  refine structureReadOrder_ld2_split (tail := speSIMDFPTail) ?_ ?_ ?_
    BranchTail.speTail.run_ok changed err
  · rcases read_result hi hp with ⟨b,u,ok,_,regs⟩ | ⟨u,bad,_,proj,_⟩
    · exact .inl ⟨b,u,ok,regs⟩
    · exact .inr ⟨u,bad,proj⟩
  · exact fun b => writeV_returns 0 (fun _ =>
      structureElemPut dbl 0 (SimdReg.readV 0 128 s.regs) b)
  · exact fun v b => writeV_returns 1 (fun _ =>
      structureElemPut dbl 0 (SimdReg.readV 1 128 v.regs) b)

end IsaWitness.Release.Export.Memory.Lanes
