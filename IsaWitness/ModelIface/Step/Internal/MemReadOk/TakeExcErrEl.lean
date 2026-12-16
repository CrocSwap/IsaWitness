/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.ErrElBase
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.TakeExcErrEl`: `AArch64_TakeException` error-path EL non-EL0 proof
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

omit hMF hSF in
theorem haveTme_depth_false {s : State} (htme : TmeOk s) :
    ((do
      if ((← do HaveTME ()) : Bool) then
        (do let w ← ((do readReg Register.TSTATE) : SailM TMState)
            pure ((w.depth >b 0) : Bool))
      else pure false) : SailM Bool) s = .ok false s := by
  unfold HaveTME IsFeatureImplemented
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure]
  rcases htme with hno | hz
  · have hf : (s.regs.FeatureImpl)[Int.toNatChecked (num_of_Feature Feature.FEAT_TME)]! = false :=
      hno
    simp [Register.FeatureImpl, hf, EStateM.pure]
  · cases hb : (s.regs.FeatureImpl)[Int.toNatChecked (num_of_Feature Feature.FEAT_TME)]!
    · simp [Register.FeatureImpl, hb, EStateM.pure]
    · simp [Register.FeatureImpl, Register.TSTATE, hb, hz, EStateM.bind, EStateM.get, EStateM.pure]

omit hMF hSF in
theorem skip_failTx_exc {P : State → Prop} {α : Type} (hP : ∀ s, P s → TmeOk s)
    (k : SailM Unit) (rest : SailM α) (hrest : ExcNonEl0 P rest) :
    ExcNonEl0 P (EStateM.bind (do
      if ((← do HaveTME ()) : Bool) then
        (do let w ← ((do readReg Register.TSTATE) : SailM TMState)
            pure ((w.depth >b 0) : Bool))
      else pure false) fun b => EStateM.bind (if (b
        : Bool) then k else pure ()) fun _ => rest) := by
  intro s hs
  have hf := haveTme_depth_false (hP s hs)
  simp only [EStateM.bind, hf]
  simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  exact hrest s hs

omit hMF hSF in
theorem endOfInstr_postEl : ExcNonEl0 PostEl (EndOfInstruction ()) := by
  intro s ⟨hel, _⟩
  unfold EndOfInstruction sailThrow PreSail.sailThrow
  simp only [EStateM.throw]
  intro _; exact hel

omit hMF hSF in
theorem vbar0_exc {P : State → Prop} {β : Type} (f : BitVec 64 → SailM β) :
    ExcNonEl0 P (EStateM.bind (VBAR_read 0#2) f) := by
  intro s _
  unfold VBAR_read EL1 EL2 EL3 Unreachable undefined_bitvector_at PreSail.undefined_bitvector_at
    PreSail.chooseAt ArmFull.assert PreSail.assert
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, get, getThe, MonadStateOf.get,
    EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure,
    beq_iff_eq, BitVec.reduceEq, ↓reduceIte, Bool.false_eq_true, throw]
  intro h; cases h

omit hMF hSF in
theorem bind_setEL {β : Type} {target_el : BitVec 2} (hne : target_el ≠ 0#2)
    (f : PUnit → SailM β) (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 TmeOk (EStateM.bind (readReg Register.PSTATE) fun w =>
      EStateM.bind (writeReg Register.PSTATE { w with EL := target_el }) f) := by
  intro s htme
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  have h1 := hf { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := target_el } } }
    ⟨hne, htme⟩
  cases h
    : f () { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := target_el } } } with
  | ok a t => rw [h] at h1; exact h1.2
  | error e t => rw [h] at h1; exact h1

-- Projection frames on `tmeProj` (pre-EL) and `elTmeProj` (post-EL).
source_success_projection_frame haveEL_tme : fun (el : BitVec 2) => HaveEL el using tmeProj
source_success_projection_frame elUsingAArch32_tme :
  fun (el : BitVec 2) => ELUsingAArch32 el using tmeProj
source_success_projection_frame usingAArch32_tme : fun (u : Unit) => UsingAArch32 u using tmeProj
source_success_projection_frame haveIESB_tme : fun (u : Unit) => HaveIESB u using tmeProj
source_success_projection_frame sctlrRead_tme : fun (el : BitVec 2) => SCTLR_read el using tmeProj
source_success_projection_frame haveDoubleFault_tme :
  fun (u : Unit) => HaveDoubleFaultExt u using tmeProj
source_success_projection_frame insertIESB_tme :
  fun (el : BitVec 2) => InsertIESBBeforeException el using tmeProj
source_success_projection_frame takeUnmasked_tme :
  fun (b : Bool) => TakeUnmaskedPhysicalSErrorInterrupts b using tmeProj
source_success_projection_frame haveBRB_tme : fun (u : Unit) => HaveBRBExt u using tmeProj
source_success_projection_frame brbeExc_tme :
  fun (rec : ExceptionRecord) (per ta : BitVec 64) (el : BitVec 2) (ts : Bool) =>
    BRBEException rec per ta el ts using tmeProj
source_success_projection_frame haveSME_tme : fun (u : Unit) => HaveSME u using tmeProj
source_success_projection_frame maybeZeroSVE_tme :
  fun (el : BitVec 2) => MaybeZeroSVEUppers el using tmeProj
source_success_projection_frame maybeZeroReg_tme :
  fun (u : Unit) => AArch64_MaybeZeroRegisterUppers u using tmeProj
source_success_projection_frame resetSVE_tme : fun (u : Unit) => ResetSVEState u using tmeProj
source_success_projection_frame getPSR_tme :
  fun (st : ExceptionalOccurrenceTargetState) (w : Nat) => GetPSRFromPSTATE st w using tmeProj
source_success_projection_frame el2Enabled_tme : fun (u : Unit) => EL2Enabled u using tmeProj
source_success_projection_frame isInHost_tme : fun (u : Unit) => IsInHost u using tmeProj
source_success_projection_frame haveNV_tme : fun (u : Unit) => HaveNVExt u using tmeProj
source_success_projection_frame haveNV2_tme : fun (u : Unit) => HaveNV2Ext u using tmeProj
source_success_projection_frame haveGCS_tme : fun (u : Unit) => HaveGCS u using tmeProj
source_success_projection_frame getEXLOCKEN_tme :
  fun (u : Unit) => GetCurrentEXLOCKEN u using tmeProj
source_success_projection_frame reportExc_tme :
  fun (rec : ExceptionRecord) (el : BitVec 2) => AArch64_ReportException rec el using tmeProj
source_success_projection_frame vbarRead_tme : fun (el : BitVec 2) => VBAR_read el using tmeProj
source_success_projection_frame constrainBool_tme :
  fun (c : Unpredictable) => ConstrainUnpredictableBool c using tmeProj

end IsaWitness.Std.Mem.MemReadOk
