/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Proof.S3Undefined

/-!
# The UNDEFINED handler entry without `UserReady` (D224 item b)

`undefined_entry` takes `UserReady f s` at the program's error state, which the run invariant (`ExecW`) does not
carry. A generated use search (all bodies reachable from `undefined_entry`, 37891 constants) finds that only the
fields `el0`, `aarch64` and `aa64el0` are ever projected, through `undefinedFaultRoute_taken` and
`take_at_known_cut` (only `el0`). All three are `CycleExecReady` facts (`StepReady.user`). So `undefined_entryV2`
is `undefined_entry` without the `UserReady` premise (rule 7: the original stays), and no `UserReady` frame across
the run is needed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame
open ArmFull.Register
open IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std (State)
set_option autoImplicit false

/-- `take_at_known_cut` with `UserReady` replaced by the one field it uses. -/
private theorem take_at_known_cutE0 (s entry : State) (kind : Exception)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (el0 : s.regs.PSTATE.EL = EL0) (configuration : EntryLivenessConfig s.regs)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry)
    (facts : CutFacts s kind rec entry) (hk : EntryLivenessKind kind)
    (enc : EntryReportReadsLength kind → s.regs.«__ThisInstrEnc» ≠ .__T16) :
    ∃ t, AArch64_TakeException el rec ret off entry = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨same, actualKind, pa⟩ := facts
  have sameEl : entry.regs.PSTATE.EL = s.regs.PSTATE.EL :=
    congrArg (fun r => r.PSTATE.EL) same
  have sameInstr : entry.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» :=
    congrArg (fun r => r.«__ThisInstrEnc») same
  have hRecord : EntryLivenessRecord entry.regs rec := by
    apply EntryLivenessRecord.intro (actualKind ▸ hk) _ pa
    intro reads
    rw [sameInstr]
    exact enc (actualKind ▸ reads)
  exact takeException_el0_taken el rec ret off entry ctx quiet
    (sameEl.trans el0) (entryConfig_sameWithoutSingleStep configuration same) hRecord

/-- `undefinedFaultRoute_taken` with `UserReady` replaced by the one field it uses. -/
private theorem undefinedFaultRoute_takenE0 (s entry : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (el0 : s.regs.PSTATE.EL = EL0) (configuration : EntryLivenessConfig s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      undefinedFaultRoute next () s = next el rec ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, AArch64_UndefinedFault () s = .error (.User (.Error_ExceptionTaken ())) t := by
  have facts := checkedCut (fun k => undefinedFaultRoute k ()) s entry el rec ret off routed _
    (undefChecked s el0)
  obtain ⟨t, ht⟩ := take_at_known_cutE0 s entry .Exception_Uncategorized el rec ret off
    el0 configuration ctx quiet facts ((entryLivenessKind_iff _).mpr (.inl (.inr (.inl rfl)))) (by
      intro h
      simp [entryReportReadsLength_iff] at h)
  exact ⟨t, by rw [← undefinedFaultRoute_agrees, routed, ht]⟩

end IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **UNDEFINED handler entry, version 2 (no `UserReady`).** As `undefined_entry`; the three `UserReady` fields it
used come from `CycleExecReady`. -/
theorem undefined_entryV2 (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w ex s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined s t ∧ EdscrOk t ∧ CycleEpilogueReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have rEl0 : s.regs.PSTATE.EL = 0#2 := step.user.el0
  have rA64 : s.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have rAa64 : featureAt s.regs .FEAT_AA64EL0 = true := step.user.aa64el0
  have a64 : UsingAArch32 () s = .ok false s := usingAArch32_false s rA64 (by simp [rAa64])
  obtain ⟨entry, rec, same, routed, hty⟩ := undefinedCutTy s rEl0
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have noTme : featureAt s.regs .FEAT_TME = false := controls.2.1
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 noTme
  have quiet := catchQuiet_of_off s entry step.off same
  obtain ⟨t, result⟩ := undefinedFaultRoute_takenE0 s entry target rec s.regs._PC 0
    rEl0 controls.1 routed ctx quiet
  have actual : AArch64_TakeException target rec s.regs._PC 0 entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← undefinedFaultRoute_agrees, routed] at result
    exact result
  have trapped' : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true := by
    rw [Bool.or_assoc, trapped, Bool.or_true]
  have handler : execHandler enc w ex s = AArch64_UndefinedFault () s := by
    simp only [execHandler, trapped', ite_true, bind, EStateM.bind, a64, Bool.false_eq_true, ite_false]
  have receipt := ((Iesb.takeException_observed target rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t actual).2
  have entryPhase : CycleExecReady entry := (cycleExecReady_iff entry).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have enables : target = EL2 → ∃ u, EL2Enabled () entry = .ok true u := by
    intro at2
    have enabled := undefTarget_el2 _ _ at2
    have query := el2Enabled_run entry
    rw [el2Enabled_congr s entry same.1 step.user.noAArch32Above.2.2, enabled] at query
    exact ⟨_, query⟩
  have epilogue : CycleEpilogueReady t := entry_epilogue_of_exec entryPhase receipt levels enables
  have hne : target ≠ 0#2 := by rcases levels with h | h <;> rw [h] <;> decide
  have hEL : t.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  refine ⟨t, by rw [handler, result], ?_, ?_, epilogue⟩
  · unfold ExceptionOutcomeFrom
    exact ⟨target, rec, s.regs._PC, 0, levels.elim .inl (fun h => .inr (.inl h)), by rw [hty]; rfl, hEL,
      Iesb.receipt_transport [] (List.nil_sublist _) target rec s.regs._PC 0 hne s entry t rA64
        (by rw [same.1]; rfl) same.2.1 same.2.2.1 receipt,
      fun h => by rw [hty] at h; cases h⟩
  · unfold EdscrOk
    rw [takeException_preserves_edscr target hne rec s.regs._PC 0 entry t ctx quiet actual, same.1]
    rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide

end

end IsaWitness.Std.Cycle.Proof
