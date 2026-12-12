/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryVlow
public import IsaWitness.Std.Cycle.Proof.S3FetchExcElrV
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

public import IsaWitness.Std.Cycle.Proof.S3UndefinedV2
import all IsaWitness.Std.Cycle.Proof.S3UndefinedV2

public import IsaWitness.Std.Cycle.Proof.S3RetryEodV2
public import IsaWitness.Std.Cycle.Proof.S3SvcCallsV
public import IsaWitness.Std.Cycle.Proof.UndefinedProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Cycle.Proof.SeeProjection
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Base.Inventory.Defs
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Kit.UserView.Defs
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3Calls
public import IsaWitness.Std.Cycle.Proof.RetryNoDataV3
import all IsaWitness.Std.Cycle.Proof.RetryTailProjection
open IsaWitness.Std.Leak IsaWitness.Std.Regime IsaWitness.Std.Exception.Drive IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem undefinedHandler_noDataV3 (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w ex s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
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
  exact ⟨t, by rw [handler, result], entry_noDataV3 same ctx quiet actual⟩

public theorem retryEod_noDataV3 {x u : State} (h : ExecInvW [.bInt .SEE] x u) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b ∧
      ∀ t, SyncEnd b t → EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] := by
  have ew := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have ready := ((cycleExecReady_iff _).1 ew.1).1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (eod_off u hb)
  rw [eod_on_btc u hb ready.aarch64 ready.aa64el0, btc_run u hb ready.aarch64 ready.aa64el0]
  split
  · rw [bteAt_run]
    obtain ⟨b, tr, ep, nd⟩ := branchTargetException_noDataV3 (pcBits u) u ew.1 ew.2.1.1 (encNeT16_of_execInvW h)
    exact .inr ⟨b, tr, fun t sync => noDataV3_trans nd (syncEnd_noDataV3 sync ep)⟩
  · exact .inl rfl

public theorem noTargetRetry_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H0 : S3Hyp inv s c acc) (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wr : WitnessedRetry inv s c acc) (h : NoTargetRetryV2 real inv s t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have H := H0.toS3HypBase
  obtain ⟨f,x,drawn,w,d,cs,e,r,e',b,reach,cl,hc,ctx,err,see,_,_,tailCase,failed,_,last⟩ := h
  have canon := H.invCanon _ _ d.inInv
  have hr : ExecInvW [.bInt .SEE] x r :=
    (S3SeeCleanTable.seeClean_fullInventory _ _ canon real cs hc d.fields).execInvW
      (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
      (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs hc d.fields)
      ⟨(reachExec_execInv_base H reach).1, Exception.restore_self _ _⟩ err see
  have pre := (retry_noDataV3 H0 host wr reach cl hc ctx err see).1
  refine noDataV3_trans pre ?_
  rcases tailCase with un | ⟨_,hint⟩
  · rw [un] at failed
    rcases retryEod_noDataV3 hr with ok | ⟨u, bad, post⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _ at failed
      cases failed
      rcases last with ⟨_, handler, _⟩ | ⟨bad, _⟩
      · obtain ⟨_, tr, eq⟩ := undefinedHandler_noDataV3 r hr.1.1.1 hr.1.1.2.1.1 drawn.1 drawn.2 (.Error_Undefined ()) rfl
        cases handler.symm.trans tr
        exact eq
      · cases bad
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
      exact post t (retry_exception last nz).1
  · rw [hint] at failed
    have hi := retryHintInv hr
    rcases retryEod_noDataV3 hi with ok | ⟨u, bad, post⟩
    · simp only [EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) _ = _ at failed
      cases failed
      exact absurd hi.1.1.1.1.user.el0 (retry_exception last nz).2
    · simp only [EStateM.bind, bad] at failed
      cases failed
      exact noDataV3_trans (u := BtiStep.bumpsState [4018] { r with regs := Register.SEE.set 104 r.regs })
        (noDataV3_of_events_eq rfl) (post t (retry_exception last nz).1)

end IsaWitness.Std.Cycle.Proof

