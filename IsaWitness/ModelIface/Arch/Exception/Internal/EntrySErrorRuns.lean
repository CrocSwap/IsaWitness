/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! AArch64 entry's post-vector survey cannot raise a physical SError in the pinned model. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Exception.IntHookEl0
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

private theorem pendingPhysical_entry_frame (s0 : State) (above : s0.regs.PSTATE.EL ≠ EL0)
    (mask : BitVec 3) : RegsFrameOk (AArch64_PendingUnmaskedPhysicalInterrupts mask) s0 := by
  have hs : RegsFrameOk (SCTLR_read__1 ()) s0 := by
    intro t ht
    have he : t.regs.PSTATE.EL ≠ EL0 := by rwa [ht]
    exact ⟨_, _, (sctlr_current_entry_eq _ t rfl he).trans (sctlr_entry_run _ t he), frame_bump _ _⟩
  have hi := RegsFrameOk.ofFrameOk (s0 := s0) t_irq
  have hn := RegsFrameOk.ofFrameOk (s0 := s0) t_nmi
  have hv := RegsFrameOk.ofFrameOk (s0 := s0) t_vhe
  have he := RegsFrameOk.ofFrameOk (s0 := s0) FrameOk.el2En
  have hu := RegsFrameOk.ofFrameOk (s0 := s0) (FrameOk.elUsing EL2 (by decide))
  have h3 := RegsFrameOk.ofFrameOk (s0 := s0) (FrameOk.haveEL EL3)
  have rP : RegsFrameOk (readReg Register.PSTATE : SailM ProcState) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have rH : RegsFrameOk (readReg Register.HCR_EL2 : SailM (BitVec 64)) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have rS : RegsFrameOk (readReg Register.SCR_EL3 : SailM (BitVec 64)) s0 :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (first | rframe_step
                | (refine fun t ht => ?_; simp only [ht]; revert t ht; show RegsFrameOk _ s0))

theorem pollPhysicalSError_entry_ok (req : Bool) (s : State)
    (above : s.regs.PSTATE.EL ≠ EL0) (hn : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t, TakeUnmaskedPhysicalSErrorInterrupts req s = .ok () t ∧ Frame s t := by
  have h64 : UsingAArch32 () s = .ok false s := usingAArch32_false s hn (by simp [aa64])
  let mask := s.regs.PSTATE.A +++ (s.regs.PSTATE.I +++ s.regs.PSTATE.F)
  obtain ⟨v, t, hp, hf⟩ := pendingPhysical_entry_frame s above mask s rfl
  have hse := Iesb.pending_a64_no_serror mask s t v hp
  have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  exact ⟨t, by simp only [TakeUnmaskedPhysicalSErrorInterrupts, Bind.bind, EStateM.bind, h64,
    Bool.false_eq_true, ite_false, read, show s.regs.PSTATE.A +++ (s.regs.PSTATE.I +++
        s.regs.PSTATE.F) = mask from rfl,
    hp, hse, Pure.pure, EStateM.pure], hf⟩

end IsaWitness.Std.Exception

