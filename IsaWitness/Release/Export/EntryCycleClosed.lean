/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.OtherActualDefs
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.S3V2
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.ProjOfExec
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

/-! # User Lane L5C (`#190` `EntryCycle357S`): join actual entry regs to exact receipt guard -/

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults IsaWitness.Release.Export.Host
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry

namespace IsaWitness.Release.Export.EntryCycleClosed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- Converse with host configuration: `k = 4#64 ↔ ESR.EC = 21 ∧ cycleSvcWord s ≠ none`. -/
theorem entryOffset_host_exact {s t : State}
    (off : EntryOffset s t) (pc : EntryHostPC s t) (host : SvcHost s) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
        Boundary.cycleSvcWord s ≠ none) := by
  obtain ⟨k, hk, eq, syn⟩ := off
  refine ⟨k, hk, eq, syn, ?_⟩
  rintro ⟨ec, word⟩
  have h : (projRegs t).pc - k = (projRegs s).pc := congrArg (fun r => r.pc) eq
  have he := h.trans (pc host ec word).symm
  have ha := congrArg (fun b => (projRegs t).pc - b) he
  simpa [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.add_comm] using ha

end IsaWitness.Release.Export.EntryCycleClosed
end
