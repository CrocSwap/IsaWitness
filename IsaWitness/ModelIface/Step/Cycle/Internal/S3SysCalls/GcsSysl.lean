/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.SysOpsWCall
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Unalloc
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-! # SYSL dispatch (`AArch64_SysInstrWithResult`) at EL0 (D1029) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem ite_apply_pos' {α β : Type} {c : Prop} [Decidable c]
    (a b : α → β) (x : α) (hc : c) : (if c then a else b) x = a x := by
  simp [hc]

private theorem genMpamGCS_eq_GPR (el : BitVec 2) :
    GenMPAMatEL .AccessType_GCS el = GenMPAMatEL .AccessType_GPR el := by
  unfold GenMPAMatEL
  rfl

private theorem genMpamCurGCS_run (r : Regs) (s : State) (hs : s.regs = r)
    (h0 : r.PSTATE.EL = EL0) (h32 : noAArch32Above r)
    (h64 : featureAt r .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid r) (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL .AccessType_GCS s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
  have heq : GenMPAMcurEL .AccessType_GCS s = GenMPAMcurEL .AccessType_GPR s := by
    unfold GenMPAMcurEL; simp only [genMpamGCS_eq_GPR]
  rw [heq]
  exact genMpamCur_run r s hs h0 h32 h64 hv hn

private theorem newAccDescGCS_run (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad, NewAccDesc .AccessType_GCS s =
      .ok ad (skipState (accSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  apply Exists.intro
  unfold NewAccDesc
  simp only [bind_assoc]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (genMpamCurGCS_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  simp only [accSites, skipState_append, pure, EStateM.pure]
  rfl

private theorem skipState_mem' (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
private theorem skipState_tags' (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem createAccDescGCS_same (el : BitVec 2) (op : MemOp) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad t, CreateAccDescGCS el op s = .ok ad t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨ad, h⟩ := newAccDescGCS_run s h0 h32 h64 hv hn
  let t := skipState (accSites s.regs) (bumpState 769 s)
  have hrun : ∃ ad', CreateAccDescGCS el op s = .ok ad' t := by
    apply Exists.intro
    unfold CreateAccDescGCS
    exact (bind_okS h).trans rfl
  obtain ⟨ad', hrun⟩ := hrun
  exact ⟨ad', t, hrun, by simp only [t, skipState_regs]; rfl,
    (skipState_mem' _ _).trans rfl, (skipState_tags' _ _).trans rfl⟩

variable {W : Footprint} {sX : State} {Iw E : State → Prop}

private theorem accGCS_step (el : BitVec 2) (op : MemOp) {s : State}
    (hs : ExecInvW W sX s) :
    ∃ ad t, CreateAccDescGCS el op s = .ok ad t ∧ ExecInvW W sX t := by
  have u := hs.1.1.1.1.user
  obtain ⟨ad, t, h, hr, hm, ht⟩ :=
    createAccDescGCS_same el op s u.el0 u.noAArch32Above u.aa64el0 u.securityEncoding u.aarch64
  exact ⟨ad, t, h, sI_same s t hr hm ht hs⟩

theorem opsWr_gcspopm (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (hg : _get_SCR_EL3_Type_GCSEn
      (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    Ps W sX Iw E (GCSPOPM_SysInstrWithResult_785f34ad5cd557fe el op0 op1 crn op2 crm t) :=
  fun s hs => by
  have hel := el0_beq (el0_of_strong hs)
  obtain ⟨ad, s2, hAd, hs2⟩ :=
    accGCS_step (W := W) (Register.PSTATE.get s.regs).EL .MemOp_LOAD hs
  have hel2 : (Register.PSTATE.get s2.regs).EL = EL0 := el0_of_strong hs2
  have heq : GCSPOPM_SysInstrWithResult_785f34ad5cd557fe el op0 op1 crn op2 crm t s =
      .error (.User (.Error_ExceptionTaken ())) s2 := by
    unfold GCSPOPM_SysInstrWithResult_785f34ad5cd557fe
    refine (bind_ok rfl).trans ?_
    refine (ite_apply_pos' _ _ _
      (show ((Register.PSTATE.get s.regs).EL == EL0) = true from hel)).trans ?_
    refine bind_err ?_
    unfold ArmFull.Functions.GCSPOPM
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' hAd).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok (by rw [hel2]; exact gcsEnabled_el0_at hs2 hg)).trans ?_
    exact bind_err rfl
  rw [heq]; exact stepOK_eoi hEoi hs2

theorem opsWr_gcsss2 (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (hg : _get_SCR_EL3_Type_GCSEn
      (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    Ps W sX Iw E (GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf el op0 op1 crn op2 crm t) :=
  fun s hs => by
  have hel := el0_beq (el0_of_strong hs)
  obtain ⟨v1, hv1⟩ : ∃ v,
      (do undefined_bitvector_at (← occLabel 1761) 64 : SailM (BitVec 64)) s =
        .ok v (bumpState 1761 s) := ⟨_, rfl⟩
  have hs1 : ExecInvW W sX (bumpState 1761 s) := sI_same s _ rfl rfl rfl hs
  obtain ⟨a1, s2, h1, hs2⟩ :=
    accGCS_step (W := W) (Register.PSTATE.get s.regs).EL .MemOp_LOAD hs1
  obtain ⟨a2, s3, h2, hs3⟩ :=
    accGCS_step (W := W) (Register.PSTATE.get s2.regs).EL .MemOp_STORE hs2
  have hel3 : (Register.PSTATE.get s3.regs).EL = EL0 := el0_of_strong hs3
  have heq : GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf el op0 op1 crn op2 crm t s =
      .error (.User (.Error_ExceptionTaken ())) s3 := by
    unfold GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf
    refine (bind_ok rfl).trans ?_
    refine (ite_apply_pos' _ _ _
      (show ((Register.PSTATE.get s.regs).EL == EL0) = true from hel)).trans ?_
    refine bind_err ?_
    unfold ArmFull.Functions.GCSSS2
    refine (bind_ok' hv1).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' h1).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' h2).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok (by rw [hel3]; exact gcsEnabled_el0_at hs3 hg)).trans ?_
    exact bind_err rfl
  rw [heq]; exact stepOK_eoi hEoi hs3

theorem sysInstrR_step (hIw : ∀ v, ExecInvW W sX v → Iw v)
    (hTrap : Trap024OK W sX E) (hEoi : ∀ v, ExecInvW W sX v → E v)
    (hg : _get_SCR_EL3_Type_GCSEn
      (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1)
    (op0 op1 crn crm op2 t : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX Iw E (AArch64_SysInstrWithResult op0 op1 crn crm op2 t) := fun s hs => by
  unfold AArch64_SysInstrWithResult
  refine stepOK_bind_ok' rfl ?_
  unfold AArch64_AutoGen_SysInstrWithResult
  refine ps_ite _ (opsWr_gcsss2 hEoi _ _ _ _ _ _ t hg) ?_ s hs
  refine ps_ite _ (opsWr_gcspopm hEoi _ _ _ _ _ _ t hg) ?_
  exact unallocAny_ps hIw hTrap _ _ _ _ _ false t himp

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
