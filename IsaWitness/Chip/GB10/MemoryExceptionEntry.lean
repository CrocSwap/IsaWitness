/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Chip.GB10.BtiLiveness
import all IsaWitness.Std.Arch.Exception.Internal.Abt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private theorem el0DataAbortTarget_eq (enabled tge : Bool) :
    abortTarget enabled tge false = undefTarget enabled tge := by
  rw [undefTarget_eq]
  simp only [abortTarget, Bool.or_false]
  rfl

/-- Close the actual data-abort handoff with the entry proof at the state after
the fault event. The original model record and marker are retained. -/
private theorem dataAbort_taken_of_ordinaryEntry (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt s.regs .FEAT_PFAR = false)
    (noRme : featureAt s.regs .FEAT_RME = false) (noTme : featureAt s.regs .FEAT_TME = false)
    (notHalted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (entry : ∀ record recorded, record.exceptype = .Exception_DataAbort → record.pavalid = false →
      recorded.regs = s.regs →
      Iesb.EntryCtx (abortTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) false) recorded →
      CatchQuiet recorded →
      ∃ final, AArch64_TakeException
        (abortTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) false)
        record s.regs._PC 0 recorded = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, rfl⟩, same, exactRun⟩ :=
    dataAbort_handoff_with_record va fault s user shape data noNv2 noPfar
  let recorded : State := {beforeHook with events := beforeHook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) beforeHook = .ok () recorded := rfl
  have regs : recorded.regs = s.regs := same.1
  have recordedUser := userCtx_congr user regs
  have recordedTarget :
      abortTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) false =
        undefTarget (el2Enabled recorded).1 ((Register.HCR_EL2.get recorded.regs).getLsbD 27) := by
    rw [el0DataAbortTarget_eq, el2Enabled_congr s recorded regs user.noAArch32Above.2.2, regs]
  have ctx := branchTargetEntry_ctx_of_halted recorded recorded (same_refl' recorded)
    recordedUser (by rw [regs]; exact notHalted)
    (by rw [regs]; exact noRme) (by rw [regs]; exact noTme)
  have recordedQuiet : CatchQuiet recorded := by
    unfold CatchQuiet at *
    rwa [regs]
  obtain ⟨final, completed⟩ := entry record recorded kind noPa regs (by rw [recordedTarget]; exact ctx) recordedQuiet
  exact ⟨final, exactRun.trans ((bind_okS log).trans completed)⟩

/-- Close a stack-alignment handoff at its actual routed EL1 or EL2 entry. -/
private theorem spAlignmentFault_taken_of_ordinaryEntry (s : State)
    (user : Debug.UserCtx s) (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false) (notHalted : haltedAt s.regs = false)
    (quiet : CatchQuiet s)
    (entry : ∀ record before, record.exceptype = .Exception_SPAlignment → record.pavalid = false →
      before.regs = s.regs →
      Iesb.EntryCtx (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)) before →
      CatchQuiet before →
      ∃ final, AArch64_TakeException
        (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27))
        record s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, _, _, noPa, rfl⟩, frame, exactRun⟩ :=
    spAlignmentFault_handoff_with_record s user.el0 user.noAArch32Above.2.2
  have guards := branchTargetEntry_ctx_of_halted s before frame user notHalted noRme noTme
  have quietBefore : CatchQuiet before := by unfold CatchQuiet at *; rwa [frame.1]
  obtain ⟨final, completed⟩ := entry record before kind noPa frame.1 guards quietBefore
  exact ⟨final, exactRun.trans completed⟩


end IsaWitness.Std.UserView.Decode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem dataAbort_taken_of_matches (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (notHalted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final := by
  have core := matchesChip_of_full matched
  have noNv2 : featureAt s.regs .FEAT_NV2 = false :=
    featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have noPfar : featureAt s.regs .FEAT_PFAR = false :=
    featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  refine dataAbort_taken_of_ordinaryEntry va fault s user shape data noNv2 noPfar
    (featureAt_of_commonFeature core gb10_no_rme) (gb10_no_tme matched) notHalted quiet ?_
  intro record before kind noPa regs ctx catchQuiet
  have latch : ThisInstrA64 before.regs := regs.symm ▸ encoding
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl kind)))))))) (fun _ => latch.not_t16) noPa
  exact takeException_el0_taken _ record s.regs._PC 0 before ctx catchQuiet
    (regs.symm ▸ user.el0) (regs.symm ▸ entryLivenessConfig_of_matches matched) recordReady

theorem spAlignmentFault_taken_of_matches (s : State)
    (user : Debug.UserCtx s) (notHalted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) final := by
  refine spAlignmentFault_taken_of_ordinaryEntry s user
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme)
    (gb10_no_tme matched) notHalted quiet ?_
  intro record before kind noPa regs ctx catchQuiet
  have noLength : ¬ EntryReportReadsLength record.exceptype := by
    simp [entryReportReadsLength_iff, kind]
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro (by simp [entryLivenessKind_iff, kind]) (fun h => False.elim (noLength h)) noPa
  exact takeException_el0_taken _ record s.regs._PC 0 before ctx catchQuiet
    (regs.symm ▸ user.el0) (regs.symm ▸ entryLivenessConfig_of_matches matched) recordReady


end IsaWitness.Chip.GB10

end
