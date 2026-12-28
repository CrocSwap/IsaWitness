/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.CallRun
public import IsaWitness.ModelIface.Step.Export.UserBti
public import IsaWitness.ModelIface.Step.Export.S3Undef
/-! No-target SEE retries never enter with exception class 21 (for any word). -/


@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem retry_exception {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    {x b t : State} (last : RetryEndV2 w drawn (.Error_ExceptionTaken ()) x b t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : SyncEnd b t ∧ b.regs.PSTATE.EL ≠ 0#2 := by
  rcases last with ⟨bad, _⟩ | ⟨_, ⟨_, _, _, bad⟩ | ⟨_, _, sync⟩⟩
  · cases bad
  · exact absurd bad nz
  · exact ⟨sync, fun h => nz (sync.2.1.elPreserved.trans h)⟩

private theorem retryEod_nonSvc {u : State} (ready : CycleExecReady u)
    (frame : ExecFrame u.regs) (it : Register.ShouldAdvanceIT.get u.regs = false) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b ∧
      NonSvcExit b := by
  have hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts := inferInstance
  have hB : IsaWitness.ModelIface.Step.UserBti.Facts := inferInstance
  have usr := ready.1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (hEod.eod_off u hb)
  rw [hEod.eod_on_btc u hb usr.aarch64 usr.aa64el0,
    hEod.btc_run u hb usr.aarch64 usr.aa64el0]
  split
  · rw [hEod.bteAt_run]
    obtain ⟨el, rec, entry, b, lvl, ty, _, _, _, _, run, ht, hr, _, _, spe, ss⟩ :=
      hB.bti_take (pcBits u) u ready frame.1.1 frame.1.2.1 frame.2 it
    have nec := esr_ne_svc_of_receipt (lvl.imp_right Or.inl)
      (by rw [ty]; intro h; cases h) (by rw [ty]; intro h; cases h)
      (by rw [ty]; intro h; cases h) ht hr
    exact .inr ⟨b, run, fun _ => ⟨⟨spe, ss⟩, nec⟩⟩
  · exact .inl rfl

/-- Any `NoTargetRetryV2` cycle ending outside EL0 has exception class ≠ 21. -/
theorem retry_ne_svc {real : Type} [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG fullInventory inv s c acc)
    (_cfg : CfgScope s) (_wr : WitnessedRetry inv s c acc)
    (h : NoTargetRetryV2 real inv s t) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21 := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hU : IsaWitness.ModelIface.Step.S3Undef.Facts := inferInstance
  obtain ⟨f, x, drawn, w, d, cs, e, r, e', b, reach, cl, hc, ctx, err, see, _, _,
    tailCase, failed, _, last⟩ := h
  have hr : ExecInvW [.bInt .SEE] x r :=
    hF.seeRetryInv_of_link H.invCanon (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx err see
      (hF.reachExec_execInv H reach).1
  rcases tailCase with un | ⟨_, hint⟩
  · rw [un] at failed
    rcases retryEod_nonSvc hr.1.1.1 hr.1.1.2.1 hr.1.1.2.2.2.1 with ok | ⟨u, bad, exit⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _ at failed
      cases failed
      rcases last with ⟨_, _, hout⟩ | ⟨bad, _⟩
      · exact entryEsr_ne_svc hout (by decide) (by decide) (by decide)
      · cases bad
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
      exact syncEnd_nonSvc (retry_exception last nz).1 exit nz
  · rw [hint] at failed
    let v := BtiStep.bumpsState [4018] { r with regs := Register.SEE.set 104 r.regs }
    have hi : CycleExecReady v :=
      hU.see_same_ready (s := { r with regs := Register.SEE.set 104 r.regs })
        rfl rfl rfl rfl (hU.see_ready 104 hr.1.1.1)
    have hfr : ExecFrame v.regs := hr.1.1.2.1
    have hit : Register.ShouldAdvanceIT.get v.regs = false := hr.1.1.2.2.2.1
    rcases retryEod_nonSvc hi hfr hit with ok | ⟨u, bad, exit⟩
    · dsimp only [v] at ok
      simp only [EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) v = _
        at failed
      dsimp only [v] at failed
      cases failed
      exact absurd hi.1.user.el0 (retry_exception last nz).2
    · dsimp only [v] at bad
      simp only [EStateM.bind, bad] at failed
      cases failed
      exact syncEnd_nonSvc (retry_exception last nz).1 exit nz


end IsaWitness.Release.Export.SvcOnly
