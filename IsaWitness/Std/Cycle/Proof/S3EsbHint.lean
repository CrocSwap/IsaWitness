/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import Lean
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.Run

public import IsaWitness.Std.Cycle.Proof.S3EsbTarget
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Cycle.Proof.S3EsbTarget

/-!
# S3: the ESB hint (error synchronization barrier) at EL0
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

variable {W : Footprint} {sX : IsaWitness.Std.State}


/-- `ExternalDebugInterruptsDisabled el` succeeds at an EL0 strong state without RME, unless `el` is a disabled EL2. -/
private theorem edid_ok (el : BitVec 2) (s : IsaWitness.Std.State) (hs : ExecInvW W sX s)
    (hrme : featureAt s.regs .FEAT_RME = false) (hel2 : el = EL2 → SimdAccess.el2At s.regs = true) :
    ∃ v t, ExternalDebugInterruptsDisabled el s = .ok v t ∧ Frame s t := by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  unfold ExternalDebugInterruptsDisabled
  obtain ⟨d, s1, h1, f1⟩ := drawBool_ok 1929 s
  rw [Regime.bind_okS h1]
  obtain ⟨ss, s2, h2, f2⟩ := secState_ok el s1 (f1.1 ▸ hrme) (f1.1 ▸ hU.noAArch32Above) (f1.1 ▸ hU.aa64el0)
    (f1.1 ▸ hel2)
  rw [Regime.bind_okS h2]
  refine dq_apply ?_ (execInvW_frame (f1.trans f2) hs) (f1.trans f2)
  cases ss <;> dq_all

private theorem pq_apply {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α} (h : PQ W sX P Q m)
    {s0 s : IsaWitness.Std.State} (hs : ExecInvW W sX s) (hP : P s.regs) (hf : Frame s0 s) :
    ∃ v t, m s = .ok v t ∧ Frame s0 t ∧ Q s0.regs v := by
  obtain ⟨v, t, h1, h2, h3⟩ := h s hs hP
  exact ⟨v, t, h1, hf.trans h2, hf.1 ▸ h3⟩


/-- With `EDSCR.INTdis = 0b00`, external debug never disables interrupts targeting EL1, EL2 or EL3. -/
private theorem pq_edid (el : BitVec 2) (hel : el = EL1 ∨ el = EL2 ∨ el = EL3) :
    PQ W sX (fun r => _get_EDSCR_Type_INTdis (Exception.edscrB r) = 0#2 ∧ (el = EL2 → SimdAccess.el2At r = true))
      (fun _ v => v = false) (ExternalDebugInterruptsDisabled el) := by
  intro s hs hP
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have hrme : featureAt s.regs .FEAT_RME = false := ((cycleExecReady_iff s).1 hs.1.1.1).2.1
  unfold ExternalDebugInterruptsDisabled
  obtain ⟨d, s1, h1, f1⟩ := drawBool_ok 1929 s
  rw [Regime.bind_okS h1]
  obtain ⟨ss, s2, h2, f2⟩ := secState_ok el s1 (f1.1 ▸ hrme) (f1.1 ▸ hU.noAArch32Above) (f1.1 ▸ hU.aa64el0)
    (f1.1 ▸ hP.2)
  rw [Regime.bind_okS h2]
  refine pq_apply (P := fun r => _get_EDSCR_Type_INTdis (Exception.edscrB r) = 0#2) (Q := fun _ v => v = false) ?_
    (execInvW_frame (f1.trans f2) hs) ((f1.trans f2).1 ▸ hP.1) (f1.trans f2)
  clear h1 h2 hP f1 f2 hU hrme
  refine pq_of_pr fun r0 hI => ?_
  unfold Havev8p4Debug
  rcases hel with rfl | rfl | rfl <;> pq_run_split
  all_goals (apply pr_pure; first | rfl | (exfalso; simp_all [intdis_bit0_of, intdis_join_of, intdis_lsb_of]))

private theorem el_ne0_cases (t : BitVec 2) (h : t ≠ EL0) : t = EL1 ∨ t = EL2 ∨ t = EL3 := by
  revert t; decide

/-- At EL0 with `PSTATE.A = 0` and `EDSCR.INTdis = 0b00`, the ESB operation finds the physical SError unmasked
    and writes nothing. -/
private theorem esbOp_frame (s : IsaWitness.Std.State) (hs : ExecInvW W sX s)
    (hA : (Register.PSTATE.get s.regs).A = 0#1) (hInt : _get_EDSCR_Type_INTdis (Exception.edscrB s.regs) = 0#2) :
    ∃ t, AArch64_ESBOperation () s = .ok () t ∧ Frame s t := by
  have hEL : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs
  have hHalt : haltedAt s.regs = false := haltedAt_of_off ((cycleExecReady_iff s).1 hs.1.1.1).1.off
  unfold AArch64_ESBOperation
  obtain ⟨_, s1, h1, f1⟩ := drawBool_ok 1930 s
  rw [Regime.bind_okS h1]
  obtain ⟨_, s2, h2, f2⟩ := drawBv_ok 1931 2 s1
  rw [Regime.bind_okS h2]
  obtain ⟨_, s3, h3, f3⟩ := drawBool_ok 1932 s2
  rw [Regime.bind_okS h3]
  have f13 := f1.trans (f2.trans f3)
  have hs3 := execInvW_frame f13 hs
  obtain ⟨⟨m, tg⟩, s4, h4, f4, ⟨hm, hne⟩, hel2⟩ :=
    (pq_and pq_target_unmasked (pq_mono (fun _ h => h.1) pq_target)) s3 hs3 ⟨f13.1 ▸ hEL, f13.1 ▸ hA⟩
  dsimp only at hm hne hel2
  subst hm
  rw [Regime.bind_okS h4]
  have f14 := f13.trans f4
  have hs4 := execInvW_frame f14 hs
  simp only [bind_assoc]
  rw [Regime.bind_okS (halted_run s4), f14.1, hHalt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨d, s5, h5, f5, hd⟩ := pq_edid (W := W) (sX := sX) tg (el_ne0_cases tg hne) s4 hs4
    ⟨f14.1 ▸ hInt, fun h => f4.1 ▸ hel2 rfl h⟩
  subst hd
  rw [Regime.bind_okS h5]
  exact ⟨s5, rfl, f14.trans f5⟩


end

end IsaWitness.Std.Cycle.Proof
