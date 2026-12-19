/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Proof.User.SvcClassify
public import IsaWitness.ModelIface.Step.Interface.UserSvc

@[expose] public noncomputable section

/-! # User Lane L1: `cycleSvcWord_interrupt`, `cycleA64Word_fetch`, `svcWord_of_reachExec`,
`decoded_svc`, `decodedAbove_svc` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

private theorem resetCheck_notReset {s : State} (h : BttNotReset s.regs) :
    resetCheck s = .ok () s := by
  unfold resetCheck
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    unfold BttNotReset at h
    generalize s.regs.Branchtypetaken = b at h ⊢
    cases b <;> first | rfl | exact False.elim (h rfl)
  simp [bind, EStateM.bind, readReg, PreSail.readReg_apply, hb, pure, EStateM.pure]

theorem cycleSvcWord_interrupt [hSvc : IsaWitness.ModelIface.Step.UserSvc.Facts]
    {s p t : State} {req : InterruptReq}
    (draw : cycleDraws s = .ok req p) (taken : TakePendingInterrupts req p = .ok true t) :
    Boundary.cycleSvcWord s = none := by
  unfold Boundary.cycleSvcWord
  rw [hSvc.cycleA64Word_interrupt draw taken]

theorem cycleA64Word_fetch [hSvc : IsaWitness.ModelIface.Step.UserSvc.Facts]
    {s x : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs) (reach : ReachFetch s x drawn)
    (observed : cycleA64Word s = some w) :
    ∃ t, __FetchInstr s.regs._PC x = .ok (.__A64, w) t := by
  obtain ⟨req, s0, s1, s2, s3, draw, pend, reset, pref, addr⟩ := reach
  have hs1regs := hSvc.s1_regs_eq_of_takePending a64 draw pend
  have nr : resetCheck s1 = .ok () s1 := resetCheck_notReset (hs1regs.symm ▸ btt)
  have hs2 : s2 = s1 := (EStateM.Result.ok.inj (reset.symm.trans nr)).2
  subst hs2
  exact hSvc.cycleA64Word_fetch_parts draw pend pref addr observed

theorem cycleSvcWord_fetch_error [hSvc : IsaWitness.ModelIface.Step.UserSvc.Facts]
    {s x : State} {drawn : __InstrEnc × BitVec 32} {e : Sail.Error exception} {t : State}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs) (reach : ReachFetch s x drawn)
    (err : __FetchInstr s.regs._PC x = .error e t) :
    Boundary.cycleSvcWord s = none := by
  unfold Boundary.cycleSvcWord
  cases h : cycleA64Word s with
  | none => rfl
  | some w =>
    obtain ⟨_, ok⟩ := cycleA64Word_fetch a64 btt reach h
    cases err.symm.trans ok

theorem svcWord_of_reachExec [hSvc : IsaWitness.ModelIface.Step.UserSvc.Facts]
    {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs)
    (hw : Boundary.cycleSvcWord s ≠ none) (hReach : ReachExec s sF sX drawn w) :
    IsSvcWord w = true := by
  obtain ⟨s4, h4, hf, -⟩ := hReach
  unfold Boundary.cycleSvcWord at hw
  cases e : cycleA64Word s with
  | none => rw [e] at hw; exact absurd rfl hw
  | some w0 =>
    rw [e] at hw
    obtain ⟨t, ht⟩ := cycleA64Word_fetch a64 btt h4 e
    have hww : w = w0 := by
      have := hf.symm.trans ht
      simp only [EStateM.Result.ok.injEq, Prod.mk.injEq] at this
      exact this.1.2
    subst hww
    by_cases hs : IsSvcWord w = true
    · exact hs
    · simp only [hs] at hw; exact absurd rfl hw

private theorem decoded_of_form {canon inv : InventoryWitnesses}
    {svcW : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc}
    (hSvcCanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some svcW)
    (hCanon : ∀ (f : Form) (W : FormWitness f), inv f = some W → canon f = some W)
    {f : Form} (hf : f = Form.svc_aarch64_instrs_system_exceptions_runtime_svc)
    (W : FormWitness f) (hinv : inv f = some W) : HEq W svcW := by
  subst hf
  have h := (hCanon _ W hinv).symm.trans hSvcCanon
  exact heq_of_eq (Option.some.inj h)

theorem decoded_svc {canon inv : InventoryWitnesses}
    {svcW : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc}
    (hSvcCanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some svcW)
    (hCanon : ∀ (f : Form) (W : FormWitness f), inv f = some W → canon f = some W)
    {w : BitVec 32} (hsvc : IsSvcWord w = true)
    {d : DecodedForm inv} (hd : classify inv w = some d) :
    d.form = Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∧ HEq d.witness svcW := by
  have hf : d.form = Form.svc_aarch64_instrs_system_exceptions_runtime_svc :=
    Option.some.inj ((classify_form hd).symm.trans (classifyForm_svc hsvc))
  exact ⟨hf, decoded_of_form hSvcCanon hCanon hf d.witness d.inInv⟩

theorem decodedAbove_svc {canon inv : InventoryWitnesses}
    {svcW : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc}
    (hSvcCanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some svcW)
    (hCanon : ∀ (f : Form) (W : FormWitness f), inv f = some W → canon f = some W)
    {w : BitVec 32} {see : Int} (hsvc : IsSvcWord w = true)
    {d : DecodedForm inv} (hd : classifyAbove inv see w = some d) :
    d.form = Form.svc_aarch64_instrs_system_exceptions_runtime_svc ∧ HEq d.witness svcW := by
  have hf : d.form = Form.svc_aarch64_instrs_system_exceptions_runtime_svc :=
    classifyFormAbove_svc hsvc (classifyAbove_form hd)
  exact ⟨hf, decoded_of_form hSvcCanon hCanon hf d.witness d.inInv⟩

end IsaWitness.Cycle.Proof.User
