/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem pendingBit (irq fiq : Bool) (mask : BitVec 3) :
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access
      ((0#1 ++ (if irq then 1#1 else 0#1) ++ (if fiq then 1#1 else 0#1)) &&& ~~~mask) 2])) == 1#1)
      = false := by
  revert irq fiq mask
  decide

theorem pending_a64_no_serror (mask : BitVec 3) (s t : State) (result : Bool × Bool × Bool)
    (h : AArch64_PendingUnmaskedPhysicalInterrupts mask s = .ok result t) :
    result.1 = false := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts at h
  repeat' (first | obtain ⟨_, _, _, h⟩ := bind_ok h)
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  obtain ⟨value, _⟩ := h
  rw [← value]
  exact pendingBit _ _ _

source_no_user pendingPhysical_noUser : fun (mask : BitVec 3) =>
    AArch64_PendingUnmaskedPhysicalInterrupts mask

source_projection_frame pendingPhysical_rmte : fun (mask : BitVec 3) =>
  AArch64_PendingUnmaskedPhysicalInterrupts mask using rmte

/-- The pinned model reports no pending physical SError. In AArch64 the survey can
advance choices, and any model error preserves the same observation. -/
public theorem serror_preserves_of_a64 (req : Bool) (s : State) (hn : s.regs.PSTATE.nRW = 0#1) :
    (∀ e t, TakeUnmaskedPhysicalSErrorInterrupts req s ≠ .error (.User e) t) ∧
    rmte (stateOf (TakeUnmaskedPhysicalSErrorInterrupts req s)) = rmte s := by
  rcases usingAArch32_nrw0 s hn with hA64 | ⟨msg, err⟩
  · have read : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
    simp only [TakeUnmaskedPhysicalSErrorInterrupts, bind, EStateM.bind, hA64, Bool.false_eq_true,
        ite_false, read]
    generalize (s.regs.PSTATE.A +++ (s.regs.PSTATE.I +++ s.regs.PSTATE.F)) = mask
    have keep := pendingPhysical_rmte mask s
    cases h : AArch64_PendingUnmaskedPhysicalInterrupts mask s with
    | ok value t =>
        have hs := pending_a64_no_serror mask s t value h
        rw [h] at keep
        exact ⟨fun e t he => by simp [hs, pure, EStateM.pure] at he,
          by simpa only [hs, Bool.false_eq_true, ite_false, pure, EStateM.pure, stateOf] using keep⟩
    | error error t =>
        rw [h] at keep
        refine ⟨?_, keep⟩
        intro e u he
        change EStateM.Result.error error t = .error (.User e) u at he
        cases he
        exact pendingPhysical_noUser mask s e _ h
  · simp only [TakeUnmaskedPhysicalSErrorInterrupts, bind, EStateM.bind, err]
    constructor
    · intro e t he
      cases he
    · rfl

end IsaWitness.Std.Exception.Iesb
