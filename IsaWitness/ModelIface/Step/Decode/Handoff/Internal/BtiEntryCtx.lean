/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchTargetNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

private theorem el2Enabled_haveEL (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  cases available : haveEL s.regs EL2
  · simp [el2Enabled, available] at h
  · rfl

private theorem undefTarget_levels (enabled tge : Bool) :
    undefTarget enabled tge = EL1 ∨ undefTarget enabled tge = EL2 := by
  rw [undefTarget_eq]
  split <;> simp

theorem catchQuiet_of_off (s t : State) (off : Debug.Off s) (same : Drive.Same s t) :
    CatchQuiet t := by
  obtain ⟨u, hu, _⟩ := off.noHalt.edeccr t same
  obtain ⟨v, hv, _⟩ := Debug.edeccr_answers t t ⟨rfl, rfl, rfl, rfl⟩
  have hz := (EStateM.Result.ok.inj (hv.symm.trans hu)).1
  change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
  exact hz


source_projection_frame bti_securityAt_frame : (fun (el : BitVec 2) => SecurityStateAtEL el)
  using (fun s : State => (s.regs, s.mem, s.tags, s.events))

/-- A64 EL0 exception entry at a routed higher level the model implements. -/
theorem bti_exceptionEntry_ctx_of_available (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levelNotZero : target ≠ EL0) (available : haveEL s.regs target = true)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (el2Enabled_congr s before same.1 user.noAArch32Above.2.2).trans
      (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := same.1 ▸ user.noAArch32Above
  refine ⟨?_, ?_, ?_, levelNotZero, same.1 ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, same.1, available]
  · have frame := elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [same.1, user.el0]
    exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [halted_run, same.1, halted]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from same.1 ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ := securityAtEL_noRme_ok target before (same.1 ▸ noRme) no32 enabled
    have frame := bti_securityAt_frame target before
    rw [ran] at frame
    simp only [stateOf] at frame
    exact ⟨value, final, ran, congrArg (·.1) frame, congrArg (·.2.1) frame,
      congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩


/-- Ordinary A64 EL0 exception entry at a routed, available EL1 or EL2 target. -/
theorem bti_exceptionEntry_ctx_of_halted (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (targetLevels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  apply bti_exceptionEntry_ctx_of_available s before same user halted noRme noTme target ?_ ?_
    targetEnabled
  · rcases targetLevels with level | level <;> rw [level] <;> decide
  · rcases targetLevels with level | level
    · rw [level]
      rfl
    · rw [level]
      exact el2Enabled_haveEL s (targetEnabled level)

/-- BTI uses the ordinary Undefined route to select EL1 or EL2. -/
theorem branchTargetEntry_ctx_of_halted (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    Iesb.EntryCtx (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)) before
      :=
  bti_exceptionEntry_ctx_of_halted s before same user halted noRme noTme _
    (undefTarget_levels _ _) (undefTarget_el2 _ _)


theorem branchTargetEntry_ctx (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (off : Debug.Off s)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    Iesb.EntryCtx (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)) before
      :=
  branchTargetEntry_ctx_of_halted s before same user (haltedAt_of_off off) noRme noTme

/-- Connect a checked exception-entry liveness theorem to the source BTI arm.
The entry context and quiet catch controls are derived at the actual handoff. -/
theorem branchTargetException_taken_of_ordinaryEntry (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (entry : let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
      ∀ before, Drive.Same s before → ∀ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget →
        Iesb.EntryCtx target before → CatchQuiet before →
        NoME (AArch64_TakeException target record s.regs._PC 0) before) :
    ∃ after, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) after
      := by
  apply branchTargetException_taken_of_entryNoME va s user nonReset
  intro before same record kind
  exact entry before same record kind (branchTargetEntry_ctx s before same user off noRme noTme)
    (catchQuiet_of_off s before off same)


/-- The branch-target report reaches ExceptionTaken when ordinary entry supports
its exact routed record. A preliminary SEE write can supply halt and catch
guards directly from the decoder source state. -/
theorem branchTargetException_taken_of_report (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (report : let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
      ∀ before, Drive.Same s before → ∀ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget → record.ipavalid = false → record.pavalid =
          false →
        Iesb.EntryCtx target before → CatchQuiet before →
        ∃ final, AArch64_TakeException target record s.regs._PC 0 before =
          .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ after, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) after
      := by
  obtain ⟨_, before, ⟨record, kind, noIpa, noPa, rfl⟩, same, routed⟩ :=
    branchTargetException_handoff_with_record va s user.el0 user.noAArch32Above.2.2
  have beforeQuiet : CatchQuiet before := by
    change (before.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [same.1]
    exact quiet
  obtain ⟨final, actual⟩ := report before same record kind noIpa noPa
    (branchTargetEntry_ctx_of_halted s before same user halted noRme noTme) beforeQuiet
  exact ⟨final, routed.trans actual⟩




/-- A checked report producer operates at the decoder's exact post-SEE state.
The decoder prefix changes only SEE and choice occurrences. -/
theorem takenBtiEdge_of_profileReport {form : Form} (sites : List Nat) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs)
    (noRme : featureAt s.regs .FEAT_RME = false) (noTme : featureAt s.regs .FEAT_TME = false)
    (entry :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      let target := undefTarget (el2Enabled after).1 ((Register.HCR_EL2.get after.regs).getLsbD 27)
      ∀ before, Drive.Same after before → ∀ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget → record.pavalid = false →
        Iesb.EntryCtx target before → CatchQuiet before → ThisInstrA64 before.regs →
        ∃ final, AArch64_TakeException target record after.regs._PC 0 before =
          .error (.User (.Error_ExceptionTaken ())) final) :
    TakenBtiEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})
      := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    constructor <;> rw [regs]
    all_goals assumption
  have halted : haltedAt after.regs = false := by rw [regs]; exact haltedAt_of_off off
  have quiet : CatchQuiet after := by
    change (after.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [regs]
    exact catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩
  have latch : ThisInstrA64 after.regs := by
    apply thisInstrA64_iff.2
    rw [regs]
    exact (thisInstrA64_iff (r := s.regs)).1 encoding
  apply (takenBtiEdge_iff after).2
  intro _ _
  obtain ⟨final, actual⟩ := branchTargetException_taken_of_report (pcBits after) after user halted
    quiet
    (by rw [regs]; exact noRme) (by rw [regs]; exact noTme) (by
      dsimp only
      intro before same record kind _ noPa ctx catchQuiet
      exact entry before same record kind noPa ctx catchQuiet (same.1 ▸ latch))
  exact ⟨.Error_ExceptionTaken (), final, actual, rfl⟩

end IsaWitness.Std.UserView.Decode
end
