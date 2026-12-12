module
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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem retryEod_projection {x u : State} (h : ExecInvW [.bInt .SEE] x u) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b ∧
      ∀ t, SyncEnd b t → projRegs t = projRegs u := by
  have ew := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have ready := ((cycleExecReady_iff _).1 ew.1).1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (eod_off u hb)
  rw [eod_on_btc u hb ready.aarch64 ready.aa64el0, btc_run u hb ready.aarch64 ready.aa64el0]
  split
  · rw [bteAt_run]
    obtain ⟨b, el, rec, tr, ep, level, _, _, receipt, _, _, low⟩ :=
      branchTargetException_call_from_sV (pcBits u) u ew.1 ew.2.1.1 (encNeT16_of_execInvW h)
    refine .inr ⟨b, tr, fun t sync => ?_⟩
    obtain ⟨_, _, _, _, _, ps, _, _, fp, _⟩ := id receipt
    have ht : b.regs.PSTATE.EL = el := by
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    have nz : b.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases level with rfl | rfl <;> decide
    have lvl : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := level.imp_right Or.inl
    have kept := entryKept_of_receipt (extra := []) (s := u.regs) (t := b.regs)
      lvl rfl (by simpa only [List.append_nil] using fp)
    have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := u.regs._PC) (off := 0)
      (s := u) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
      ready.el0 ready.aarch64 lvl ht receipt kept low
    rw [projRegs_of_syncEnd sync ep nz, eq]
    simp only [← projRegs_pc_el0 ready.el0]
  · exact .inl rfl


private theorem retry_exception {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    {x b t : State} (last : RetryEndV2 w drawn (.Error_ExceptionTaken ()) x b t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : SyncEnd b t ∧ b.regs.PSTATE.EL ≠ 0#2 := by
  rcases last with ⟨bad, _⟩ | ⟨_, ⟨_, _, _, bad⟩ | ⟨_, _, sync⟩⟩
  · cases bad
  · exact absurd bad nz
  · exact ⟨sync, fun h => nz (sync.2.1.elPreserved.trans h)⟩

public theorem noTargetRetry_projection {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) (h : NoTargetRetryV2 real inv s t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : projRegs t = projRegs s := by
  obtain ⟨f,x,drawn,w,d,cs,e,r,e',b,reach,_,hc,_,err,see,_,_,tailCase,failed,_,last⟩ := h
  have canon := H.invCanon _ _ d.inInv
  have hr : ExecInvW [.bInt .SEE] x r :=
    (S3SeeCleanTable.seeClean_fullInventory _ _ canon real cs hc d.fields).execInvW
      (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
      (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs hc d.fields)
      ⟨(reachExec_execInv_base H reach).1, Exception.restore_self _ _⟩ err see
  have same := (seeRaised_projection H (d := d) hc err see).1.trans (projRegs_of_reachExec H reach)
  suffices projRegs t = projRegs r from this.trans same
  rcases tailCase with un | ⟨_,hint⟩
  · rw [un] at failed
    rcases retryEod_projection hr with ok | ⟨u, bad, post⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _ at failed
      cases failed
      rcases last with ⟨_, handler, _⟩ | ⟨bad, _⟩
      · obtain ⟨_, tr, _, eq⟩ := undefined_projection hr.1.1 drawn.1 drawn.2 (.Error_Undefined ()) rfl
        cases handler.symm.trans tr
        exact eq
      · cases bad
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
      exact post t (retry_exception last nz).1
  · rw [hint] at failed
    have hi := retryHintInv hr
    rcases retryEod_projection hi with ok | ⟨u, bad, post⟩
    · simp only [EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) _ = _ at failed
      cases failed
      exact absurd hi.1.1.1.1.user.el0 (retry_exception last nz).2
    · simp only [EStateM.bind, bad] at failed
      cases failed
      exact post t (retry_exception last nz).1

end IsaWitness.Std.Cycle.Proof
