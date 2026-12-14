/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.RctxStep

@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-! # S3 RCTX: the four RCTX system operations (`CFP`, `DVP`, `CPP`, `COSP`) at EL0 (D1029) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {W : Footprint} {sX : State} {Iw E : State → Prop}

private def EP (W : Footprint) (sX : State) (Iw E : State → Prop)
    (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → StepOK (ExecInvW W sX) Iw E (m s)

private theorem ep_bind {α β : Type} {P : Regs → Prop} {f : Regs → α}
    {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, EP W sX Iw E (fun r => P r ∧ f r = v) (k v)) :
    EP W sX Iw E P (m >>= k) := fun s hs hP => by
  obtain ⟨t, hr, hf⟩ := hm s hs
  rw [IsaWitness.Std.Regime.bind_okS hr]
  exact hk (f s.regs) t (execInvW_rmt hf hs) ⟨hf.1 ▸ hP, by rw [hf.1]⟩

private theorem ep_ite {α : Type} {P : Regs → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → EP W sX Iw E P a) (h2 : c = false → EP W sX Iw E P b) :
    EP W sX Iw E P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem ep_absurd {α : Type} {P : Regs → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : EP W sX Iw E P m :=
  fun s hs hP => (h s hs hP).elim

private theorem ep_trap1 (hTrap : Trap024OK W sX E) {P : Regs → Prop} :
    EP W sX Iw E P (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := fun s hs _ => by
  obtain ⟨fin, hrun, hE⟩ := hTrap s EL1 24 hs (Or.inr rfl) (Or.inl rfl)
  change StepOK _ _ _ (AArch64_SystemAccessTrap EL1 24 s)
  rw [hrun]; exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem ep_trap2 (hTrap : Trap024OK W sX E) {P : Regs → Prop}
    (hP : ∀ r, P r → SimdAccess.el2At r = true) :
    EP W sX Iw E P (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) := fun s hs hPs => by
  have hen : SimdAccess.el2At sX.regs = true := by
    rw [← el2At_of_execInvW hs]; exact hP _ hPs
  obtain ⟨fin, hrun, hE⟩ := hTrap s EL2 24 hs (Or.inr rfl) (Or.inr ⟨rfl, hen⟩)
  change StepOK _ _ _ (AArch64_SystemAccessTrap EL2 24 s)
  rw [hrun]; exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem ep_rp (hEoi : ∀ v, ExecInvW W sX v → E v) {P : Regs → Prop}
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (r : RestrictType) :
    EP W sX Iw E P (X_read t 64 >>= fun v => AArch64_RestrictPrediction v r) := fun s hs _ => by
  obtain ⟨v, hv⟩ := x_read_ok t ht s
  rw [bind_ok' hv]
  obtain ⟨u, hr, hf⟩ := eq_restrictPrediction (W := W) (sX := sX) v r s hs
  have hu := execInvW_rmt hf hs
  rcases hr with ⟨_, h⟩ | h
  · rw [h]; exact hu
  · rw [h]; exact stepOK_eoi hEoi hu

private theorem ep_run {P : Regs → Prop} {α : Type} {m : SailM α} (h : EP W sX Iw E P m) :
    ∀ s, ExecInvW W sX s → P s.regs → StepOK (ExecInvW W sX) Iw E (m s) := h

attribute [local irreducible] EP

local macro "ep_rctx" hTrap:term:max hEoi:term:max ht:term:max : tactic => `(tactic| (
  simp only []
  apply ep_bind (rq_readReg _); intro p
  repeat (apply ep_bind (rq_readReg _); intro _)
  refine ep_ite _ (fun hEl => ?_) (fun hEl => ep_absurd fun s hs hP => ?_)
  rotate_left
  · have h0 := el0_of_strong hs
    simp only [beq_eq_false_iff_ne] at hEl
    exact hEl (hP.1.1.1.1.1.1.2 ▸ h0)
  repeat' (first
    | exact ep_rp $hEoi _ $ht _
    | exact ep_trap1 $hTrap
    | (apply ep_trap2 $hTrap; intro r hP; simp_all [Bool.and_eq_true]; done)
    | (apply ep_bind (hm := by rc_rq_all))
    | (refine ep_ite _ (fun _ => ?_) (fun _ => ?_))
    | intro _)))

theorem opsWe_cfpRctx (hTrap : Trap024OK W sX E) (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX Iw E (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm t) :=
  fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1
  ep_rctx hTrap hEoi ht

theorem opsWe_dvpRctx (hTrap : Trap024OK W sX E) (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX Iw E (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm t) :=
  fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
  ep_rctx hTrap hEoi ht

theorem opsWe_cppRctx (hTrap : Trap024OK W sX E) (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX Iw E (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm t) :=
  fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold CPP_RCTX_SysOpsWrite_40a73711d28892b9
  ep_rctx hTrap hEoi ht

theorem opsWe_cospRctx (hTrap : Trap024OK W sX E) (hEoi : ∀ v, ExecInvW W sX v → E v)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX Iw E (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm t) :=
  fun s hs => by
  refine ep_run (P := fun _ => True) ?_ s hs trivial
  unfold COSP_RCTX_SysOpsWrite_575f6b74afb13f3b
  ep_rctx hTrap hEoi ht

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
