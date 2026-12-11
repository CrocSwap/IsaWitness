/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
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

/-!
# The UNDEFINED handler entry (core of PartUndefined)

From a cycle-execute-ready state (the program's error state), `execHandler` on an UNDEFINED/UNPREDICTABLE error
takes an `.undefined` entry measured from that state with no pre-entry writes, keeps the EDSCR status, and reaches
the epilogue.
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

private theorem undefinedCutTy (s : IsaWitness.Std.State) (el0 : s.regs.PSTATE.EL = EL0) :
    ∃ (entry : IsaWitness.Std.State) (rec : ExceptionRecord),
      Same s entry ∧ (∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        undefinedFaultRoute next () s =
          next (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27))
            rec s.regs._PC 0 entry) ∧ rec.exceptype = .Exception_Uncategorized := by
  let u := (el2Enabled s).2
  have hEL2 : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have ur : u.regs = s.regs := el2Enabled_regs s
  have hPC := thisInstrAddr_run u
  obtain ⟨rec, ⟨t, ht, tr, tm, tt, te⟩, hty, _⟩ := excSyndrome_keeps .Exception_Uncategorized u
  have frame := el2Enabled_frame s
  have hBelow : (t.regs.PSTATE.EL.toNat >b EL1.toNat) = false := by rw [tr, ur, el0]; rfl
  have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have tread : readReg Register.PSTATE t = .ok t.regs.PSTATE t := rfl
  have hH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← ur]; rfl
  rw [ur] at hPC
  refine ⟨t, rec, ⟨tr.trans ur, tm.trans frame.2.1, tt.trans frame.2.2.2.2.2.2, te.trans frame.2.2.1⟩, ?_, hty⟩
  intro next
  cases is2 : (el2Enabled s).1
  · simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true, hEL2, is2,
      Bool.false_eq_true, ite_false, pure_apply, hPC, ht, tread, hBelow, undefTarget_eq, Bool.false_and]
    rfl
  · by_cases tge : ((Register.HCR_EL2.get s.regs).getLsbD 27) = true <;>
      simp only [undefinedFaultRoute, bind, EStateM.bind, read, el0, beq_self_eq_true, ite_true, hEL2, is2,
        Bool.false_eq_true, ite_false, pure_apply, hH, hcr_tge_beq, tge, hPC, ht, tread, hBelow,
        undefTarget_eq, Bool.true_and] <;> rfl

end IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **UNDEFINED handler entry.** From a cycle-execute-ready, user-ready state `s` with the synchronous-entry
controls and the kernel-maintained configuration, `execHandler` on an UNDEFINED/UNPREDICTABLE error takes an
`.undefined` entry measured from `s` (no pre-entry writes), with the EDSCR status kept and the epilogue ready. -/
theorem undefined_entry (f : Form) (s : State) (phase : CycleExecReady s) (ready : UserReady f s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w ex s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined s t ∧ EdscrOk t ∧ CycleEpilogueReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have a64 : UsingAArch32 () s = .ok false s := usingAArch32_false s ready.aarch64 (by simp [ready.aa64el0])
  obtain ⟨entry, rec, same, routed, hty⟩ := undefinedCutTy s ready.el0
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have noTme : featureAt s.regs .FEAT_TME = false := controls.2.1
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 noTme
  have quiet := catchQuiet_of_off s entry step.off same
  obtain ⟨t, result⟩ := undefinedFaultRoute_taken f s entry target rec s.regs._PC 0
    ready controls.1 routed ctx quiet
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
      Iesb.receipt_transport [] (List.nil_sublist _) target rec s.regs._PC 0 hne s entry t ready.aarch64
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
