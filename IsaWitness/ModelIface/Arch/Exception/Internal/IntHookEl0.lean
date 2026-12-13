/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! L1 #6 (P3b): the pending-interrupt hook at an EL0 user state. The two pending-interrupt surveys
run without error
and change no register, memory, tag or event (`pendPhys_rframe`, `pendVirt_rframe`), so
`interruptHook` applies:
`TakePendingInterrupts` is `pure false` or one of the six interrupt entries. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime IsaWitness.Std.LdstKit
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception.IntHookEl0
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem skip_frame (ks : List Nat) (t : State) : Frame t (skipState ks t) := by
  induction ks generalizing t with
  | nil => exact Frame.refl t
  | cons k ks ih => exact Frame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ih (bumpState k t))

theorem sctlr1_rframe (s0 : State) (el0 : s0.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s0.regs)
    (h64 : featureAt s0.regs .FEAT_AA64EL0 = true) : RegsFrameOk (SCTLR_read__1 ()) s0 := fun t
        ht =>
  ⟨_, _, sctlr1_run t (ht ▸ el0) (ht ▸ h32) (ht ▸ h64),
    Frame.trans (skip_frame _ t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem regsFix {α : Type} {s0 : State} (f : Regs → SailM α) (h : RegsFrameOk (f s0.regs)
    s0) :
    RegsFrameOk (fun s => f s.regs s) s0 := fun t ht => by
  obtain ⟨v, t', h1, h2⟩ := h t ht
  exact ⟨v, t', by simp only [ht]; exact h1, h2⟩

theorem t_irq : FrameOk (IRQPending ()) := by unfold IRQPending; frame_tac2
theorem t_nmi : FrameOk (HaveFeatNMI ()) := by unfold HaveFeatNMI; frame_tac2
theorem t_vhe : FrameOk (HaveVirtHostExt ()) := by unfold HaveVirtHostExt; frame_tac2
theorem t_hcrx : FrameOk (IsHCRXEL2Enabled ()) := by unfold IsHCRXEL2Enabled; frame_tac2

theorem pendPhys_rframe (s0 : State) (el0 : s0.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s0.regs)
    (h64 : featureAt s0.regs .FEAT_AA64EL0 = true) (mask : BitVec 3) :
    RegsFrameOk (AArch64_PendingUnmaskedPhysicalInterrupts mask) s0 := by
  have hs := sctlr1_rframe s0 el0 h32 h64
  have hi := RegsFrameOk.ofFrameOk (s0 := s0) t_irq
  have hn := RegsFrameOk.ofFrameOk (s0 := s0) t_nmi
  have hv := RegsFrameOk.ofFrameOk (s0 := s0) t_vhe
  have he := RegsFrameOk.ofFrameOk (s0 := s0) FrameOk.el2En
  have rP : RegsFrameOk (readReg Register.PSTATE : SailM ProcState) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have rH : RegsFrameOk (readReg Register.HCR_EL2 : SailM (BitVec 64)) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (first | rframe_step
                | (refine fun t ht => ?_; simp only [ht]; revert t ht; show RegsFrameOk _ s0))

theorem pendVirt_rframe (s0 : State) (el0 : s0.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s0.regs)
    (h64 : featureAt s0.regs .FEAT_AA64EL0 = true) (mask : BitVec 3) :
    RegsFrameOk (AArch64_PendingUnmaskedVirtualInterrupts mask) s0 := by
  have hs := sctlr1_rframe s0 el0 h32 h64
  have hn := RegsFrameOk.ofFrameOk (s0 := s0) t_nmi
  have hx := RegsFrameOk.ofFrameOk (s0 := s0) t_hcrx
  have he := RegsFrameOk.ofFrameOk (s0 := s0) FrameOk.el2En
  have rP : RegsFrameOk (readReg Register.PSTATE : SailM ProcState) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have rH : RegsFrameOk (readReg Register.HCR_EL2 : SailM (BitVec 64)) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  unfold AArch64_PendingUnmaskedVirtualInterrupts
  repeat (first | rframe_step
                | (refine fun t ht => ?_; simp only [ht]; revert t ht; show RegsFrameOk _ s0))

theorem keeps_of_rframe {α : Type} {m : SailM α} {s : State} (h : RegsFrameOk m s) (t : State) (e :
    Same s t) :
    ∃ v, Keeps m t v := by
  obtain ⟨v, t', hr, f⟩ := h t e.1
  exact ⟨v, t', hr, f.1, f.2.1, f.2.2.2.2.2.2, f.2.2.1⟩

/-- From an EL0 AArch64 user state without FEAT_TME, the pending-interrupt hook returns `false` or
takes one of the six
interrupt entries, at a state with the same registers, memory, tags and events. -/
theorem interruptHook_el0 (req : InterruptReq) (s : State) (hu : Debug.UserCtx s)
    (htme : featureAt s.regs .FEAT_TME = false) :
    ∃ (Y : SailM Bool) (s' : State), Same s s' ∧ TakePendingInterrupts req s = Y s' ∧
      (Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true)) := by
  have el0 : s.regs.PSTATE.EL = 0#2 := hu.el0
  refine interruptHook_apply req s ?_ ?_ ?_ ?_
  · intro t e
    have q := usingAArch32_false t (by rw [e.1]; exact hu.aarch64) (by rw [e.1, hu.aa64el0]; rfl)
    exact ⟨t, q, rfl, rfl, rfl, rfl⟩
  · intro t e
    have q := isFeatureImplemented_query .FEAT_TME t
    rw [show featureAt t.regs .FEAT_TME = false by rw [e.1]; exact htme] at q
    exact ⟨t, q, rfl, rfl, rfl, rfl⟩
  · intro t m e
    exact keeps_of_rframe (pendVirt_rframe s el0 hu.noAArch32Above hu.aa64el0 m) t e
  · intro t m e
    exact keeps_of_rframe (pendPhys_rframe s el0 hu.noAArch32Above hu.aa64el0 m) t e

end IsaWitness.Std.Exception.IntHookEl0
