/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.TakeExcElLeaves
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.TakeExcProof`: `ExcNonEl0` for `Halt__1`, `AArch64_TakeException`, `AArch64_Abort`
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
include hMF hSF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

-- Tiny `NoUser` + `elTmeProj` leaves for `Halt__1` and `CheckExceptionCatch`.
#cache_walk_no_user ArmFull.Functions.EDSCR_write
#cache_walk_no_user ArmFull.Functions.EDSCR_read
#cache_walk_no_user ArmFull.Functions.DLR_write
#cache_walk_no_user ArmFull.Functions.DSPSR_write
#cache_walk_no_user ArmFull.Functions.DSPSR2_write
#cache_walk_no_user ArmFull.Functions.UpdateEDSCRFields
#cache_walk_no_user ArmFull.Functions.HaltingAllowed
#cache_walk_no_user ArmFull.Functions.CurrentSecurityState
#cache_walk_no_user ArmFull.Functions.HaveEL
#cache_walk_no_user ArmFull.Functions.ELUsingAArch32
#cache_walk_no_user ArmFull.Functions.HaveMTEExt
#cache_walk_no_user ArmFull.Functions.HaveBTIExt
#cache_walk_no_user ArmFull.Functions.HaveSSBSExt
#cache_walk_no_user ArmFull.Functions.HaveIESB
#cache_walk_no_user ArmFull.Functions.HaveDoubleFaultExt
#cache_walk_no_user ArmFull.Functions.HaveBRBExt
#cache_walk_no_user ArmFull.Functions.HaveSME
#cache_walk_no_user ArmFull.Functions.EL2Enabled
#cache_walk_no_user ArmFull.Functions.IsInHost
#cache_walk_no_user ArmFull.Functions.HaveNVExt
#cache_walk_no_user ArmFull.Functions.HaveNV2Ext
#cache_walk_no_user ArmFull.Functions.HaveGCS
#cache_walk_no_user ArmFull.Functions.HaveFeatNMI
#cache_walk_no_user ArmFull.Functions.HavePANExt
#cache_walk_no_user ArmFull.Functions.ELIsInHost
#cache_walk_no_user ArmFull.Functions.HaveUAOExt

source_success_projection_frame edscrWrite_elTme :
  fun (v : BitVec 32) => EDSCR_write v using elTmeProj
source_success_projection_frame edscrRead_elTme :
  fun (u : Unit) => EDSCR_read u using elTmeProj
source_success_projection_frame dlrWrite_elTme :
  fun (v : BitVec 32) => DLR_write v using elTmeProj
source_success_projection_frame dspsrWrite_elTme :
  fun (v : BitVec 32) => DSPSR_write v using elTmeProj
source_success_projection_frame dspsr2Write_elTme :
  fun (v : BitVec 32) => DSPSR2_write v using elTmeProj
source_success_projection_frame updateEdscr_elTme :
  fun (u : Unit) => UpdateEDSCRFields u using elTmeProj
source_success_projection_frame haltingAllowed_elTme :
  fun (u : Unit) => HaltingAllowed u using elTmeProj
source_success_projection_frame curSecState_elTme :
  fun (u : Unit) => CurrentSecurityState u using elTmeProj
source_success_projection_frame getPSR_elTme :
  fun (st : ExceptionalOccurrenceTargetState) (w : Nat) => GetPSRFromPSTATE st w using elTmeProj
source_success_projection_frame usingAArch32_elTme :
  fun (u : Unit) => UsingAArch32 u using elTmeProj
source_success_projection_frame haveEL_elTme :
  fun (el : BitVec 2) => HaveEL el using elTmeProj
-- Any non-EL `writeReg PSTATE` preserves `PostEl`, and any non-TSTATE `writeReg` preserves `TmeOk`.
omit hMF hSF in
theorem writeReg_other_tme {α : Type} (r : RegisterRef Regs α) (v : α)
    (hf : ∀ s : State, (r.set v s.regs).FeatureImpl = s.regs.FeatureImpl)
    (ht : ∀ s : State, (r.set v s.regs).TSTATE = s.regs.TSTATE) :
    ExcNonEl0 TmeOk (writeReg r v : SailM PUnit) := by
  intro s hs
  simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet]
  rcases hs with hno | hz
  · exact .inl (by unfold featureAt at hno ⊢; rw [hf]; exact hno)
  · exact .inr (by rw [ht]; exact hz)

omit hMF hSF in
theorem writeReg_other_postEl {α : Type} (r : RegisterRef Regs α) (v : α)
    (hel : ∀ s : State, (r.set v s.regs).PSTATE.EL = s.regs.PSTATE.EL)
    (hf : ∀ s : State, (r.set v s.regs).FeatureImpl = s.regs.FeatureImpl)
    (ht : ∀ s : State, (r.set v s.regs).TSTATE = s.regs.TSTATE) :
    ExcNonEl0 PostEl (writeReg r v : SailM PUnit) := by
  intro s ⟨he, htme⟩
  simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet]
  refine ⟨by rw [hel]; exact he, ?_⟩
  rcases htme with hno | hz
  · exact .inl (by unfold featureAt at hno ⊢; rw [hf]; exact hno)
  · exact .inr (by rw [ht]; exact hz)

end IsaWitness.Std.Mem.MemReadOk
