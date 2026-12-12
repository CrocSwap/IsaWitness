/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SysInstrPBase
public import IsaWitness.Std.Cycle.Proof.SysTrapPC
public import IsaWitness.Std.Cycle.Proof.S3RctxRestrict
import all IsaWitness.Std.Cycle.Proof.S3EsbHint
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import Lean
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs

/-! # The four RCTX operations at EL0 in the error-census form (burn-5, D407)

`S3RctxRestrict`'s `opsWe.cfpRctx` / `dvpRctx` / `cppRctx` / `cospRctx` at `GP`. The EnRCTX traps (EL1, or EL2)
give `TakenRegs` via `sysTrapPC_takenRegs`; otherwise `X_read` and `AArch64_RestrictPrediction` move only
occurrence counters and end `.ok` or by `EndOfInstruction` at EL0. The step kit (`EPP`) is `S3RctxRestrict`'s
`EP` at `ExecInvP`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)
open IsaWitness.Std.Cycle.Proof.SysGen (GP gp_eoi)

variable {W : Footprint} {sX : IsaWitness.Std.State}

attribute [local irreducible] DQ

private def EPP (W : Footprint) (sX : IsaWitness.Std.State) (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvP W sX s → P s.regs →
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX) (m s)

private theorem execInvP_frame {s t : IsaWitness.Std.State} (h : Frame s t) (hs : ExecInvP W sX s) :
    ExecInvP W sX t :=
  ⟨execInvW_frame h hs.1, by rw [h.1]; exact hs.2⟩

private theorem epp_bind {α β : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, EPP W sX (fun r => P r ∧ f r = v) (k v)) : EPP W sX P (m >>= k) :=
  fun s hs hP => by
  obtain ⟨t, hr, hf⟩ := hm s hs.1
  rw [IsaWitness.Std.Regime.bind_okS hr]
  exact hk (f s.regs) t (execInvP_frame hf hs) ⟨hf.1 ▸ hP, by rw [hf.1]⟩

private theorem epp_ite {α : Type} {P : Regs → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → EPP W sX P a) (h2 : c = false → EPP W sX P b) : EPP W sX P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem epp_absurd {α : Type} {P : Regs → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : EPP W sX P m :=
  fun s hs hP => (h s hs.1 hP).elim

private theorem el2Enabled_fstP {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) :
    (Regime.el2Enabled s).1 = SimdAccess.el2At s.regs := by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  rw [SimdAccess.el2EnabledSites s hU.noAArch32Above hU.aa64el0]

private theorem epp_trap1 {P : Regs → Prop} :
    EPP W sX P (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := fun _ hs _ =>
  sysTrapPC_takenRegs hs.1.1.1 (projRegs_of_execInvP hs) (Or.inl rfl) (Or.inr (Or.inr rfl))

private theorem epp_trap2 {P : Regs → Prop} (hP : ∀ r, P r → SimdAccess.el2At r = true) :
    EPP W sX P (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) := fun s hs hPs =>
  sysTrapPC_takenRegs hs.1.1.1 (projRegs_of_execInvP hs)
    (Or.inr ⟨rfl, by rw [el2Enabled_fstP hs.1]; exact hP _ hPs⟩) (Or.inr (Or.inr rfl))

private theorem epp_rp {P : Regs → Prop} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (r : RestrictType) :
    EPP W sX P (X_read t 64 >>= fun v => AArch64_RestrictPrediction v r) := fun s hs _ => by
  obtain ⟨v, hv⟩ := SysOpsW.x_read_ok t ht s
  rw [SysOpsW.bind_ok' hv]
  obtain ⟨u, hr, hf⟩ := eq_restrictPrediction (W := W) (sX := sX) v r s hs.1
  have hu := execInvP_frame hf hs
  rcases hr with ⟨_, h⟩ | h
  · rw [h]; exact hu
  · rw [h]; exact gp_eoi (SysOpsW.el0_of_strong hu.1)

private theorem epp_run {P : Regs → Prop} {α : Type} {m : SailM α} (h : EPP W sX P m) :
    ∀ s, ExecInvP W sX s → P s.regs →
      RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX) (m s) := h

attribute [local irreducible] EPP

macro "epp_rctx" ht:term:max : tactic => `(tactic| (
  simp only []
  apply epp_bind (rq_readReg _); intro p
  repeat (apply epp_bind (rq_readReg _); intro _)
  refine epp_ite _ (fun hEl => ?_) (fun hEl => epp_absurd fun s hs hP => ?_)
  rotate_left
  · have h0 := el0_of_execInvW hs
    simp only [beq_eq_false_iff_ne] at hEl
    exact hEl (hP.1.1.1.1.1.1.2 ▸ h0)
  repeat' (first
    | exact epp_rp _ $ht _
    | exact epp_trap1
    | (apply epp_trap2; intro r hP; simp_all [Bool.and_eq_true]; done)
    | (apply epp_bind (hm := by rq_all))
    | (refine epp_ite _ (fun _ => ?_) (fun _ => ?_))
    | intro _)))

namespace SysOpsU

/-- **CFP RCTX at EL0, census form.** -/
theorem gp_cfpRctx (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1 el op0 op1 crn op2 crm t) := fun s hs => by
  refine epp_run (P := fun _ => True) ?_ s hs trivial
  unfold CFP_RCTX_SysOpsWrite_c7a3d5c0c069ede1
  epp_rctx ht

/-- **DVP RCTX at EL0, census form.** -/
theorem gp_dvpRctx (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c el op0 op1 crn op2 crm t) := fun s hs => by
  refine epp_run (P := fun _ => True) ?_ s hs trivial
  unfold DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
  epp_rctx ht

/-- **CPP RCTX at EL0, census form.** -/
theorem gp_cppRctx (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (CPP_RCTX_SysOpsWrite_40a73711d28892b9 el op0 op1 crn op2 crm t) := fun s hs => by
  refine epp_run (P := fun _ => True) ?_ s hs trivial
  unfold CPP_RCTX_SysOpsWrite_40a73711d28892b9
  epp_rctx ht

/-- **COSP RCTX at EL0, census form.** -/
theorem gp_cospRctx (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (COSP_RCTX_SysOpsWrite_575f6b74afb13f3b el op0 op1 crn op2 crm t) := fun s hs => by
  refine epp_run (P := fun _ => True) ?_ s hs trivial
  unfold COSP_RCTX_SysOpsWrite_575f6b74afb13f3b
  epp_rctx ht

end SysOpsU

end

end IsaWitness.Std.Cycle.Proof
