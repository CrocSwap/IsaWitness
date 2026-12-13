/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Arch.Fetch.FetchControl
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem isSecureEL2Frame : FrameOk (IsSecureEL2Enabled ()) :=
  fun s => ⟨(isSecureEL2Enabled s).1, (isSecureEL2Enabled s).2, isSecureEL2Enabled_run s,
    isSecureEL2Enabled_frame s⟩

private theorem generateFromAny (s : State) (ha : noAArch32Above s.regs) (ss : SecurityState)
    (mask : BitVec 1) :
    RegsFrameOk (AArch64_GenerateDebugExceptionsFrom EL0 ss mask) s := by
  have lock : RegsFrameOk (DoubleLockStatus ()) s :=
    fun t ht => doubleLockFrame t (ht.symm ▸ ha)
  have el1 : RegsFrameOk (ELUsingAArch32 EL1) s := fun t ht =>
    Runs.mono (usingAbove t EL1 (ht.symm ▸ ha) (by decide)) fun _ _ h => h.2
  unfold AArch64_GenerateDebugExceptionsFrom
  debug_query_frames (show RegsFrameOk _ s from by first
    | exact lock
    | exact el1
    | exact fun t _ => isSecureEL2Frame t
    | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩)

private theorem el2UsingFrame (s : State) (ha : noAArch32Above s.regs) :
    RegsFrameOk (ELUsingAArch32 EL2) s := fun t ht =>
  Runs.mono (usingAbove t EL2 (ht.symm ▸ ha) (by decide)) fun _ _ h => h.2

private theorem targetFromAny (ss : SecurityState) (s : State) (ha : noAArch32Above s.regs) :
    Runs (DebugTargetFrom ss) s (fun el t => el ≠ EL0 ∧ Frame s t) := by
  have el2 := el2UsingFrame s ha
  have a64 : RegsFrameOk (HaveAArch64 ()) s := fun t _ => haveA64Frame t
  unfold DebugTargetFrom
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 650) fun l _ f => ?_))
  refine Runs.frameOk (FrameOk.undefBool l) fun _ v g => ?_
  have f0 := f.trans g
  refine Runs.bind (Runs.regsFrameOk (by
      debug_query_frames (show RegsFrameOk _ s from by first
        | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩))
    f0.1 fun ev t fev => ?_)
  have f1 := f0.trans fev
  refine Runs.bind (Runs.regsFrameOk (by
      debug_query_frames (show RegsFrameOk _ s from by first
        | exact el2
        | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩))
    f1.1 fun flag z hz => ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 651) fun l _ hl => ?_))
  refine Runs.frameOk (FrameOk.undefBvAt l 2) fun _ y hy => ?_
  have frame := f1.trans (hz.trans (hl.trans hy))
  refine Runs.ite (fun _ => Runs.pure ⟨by decide, frame⟩) (fun _ => ?_)
  refine Runs.bind (Runs.regsFrameOk (by
      debug_query_frames (show RegsFrameOk _ s from by first
        | exact a64
        | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩))
    frame.1 fun w u hu => ?_)
  exact Runs.pure ⟨by split <;> decide, frame.trans hu⟩

/-- At A64 EL0 with software step disabled, in any security state, the model only queries the
debug routing and resets the per-instruction step latch. -/
theorem checkSoftwareStep_off_anySecurity (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Runs (CheckSoftwareStep ()) s (fun _ t =>
      Frame { s with regs := Register.__InstructionStep.set false s.regs } t) := by
  unfold CheckSoftwareStep
  refine Runs.bind (Runs.bind (Runs.mono (show Runs (DebugTarget ()) s
      (fun el t => el ≠ EL0 ∧ Frame s t) from by
        unfold DebugTarget
        refine Runs.bind (Runs.mono (currentSec s hel ha hv) fun _ t ht => ?_)
        obtain ⟨rfl, f⟩ := ht
        exact Runs.mono (targetFromAny _ t (f.1.symm ▸ ha)) fun _ _ h => ⟨h.1, f.trans h.2⟩)
    fun el v h => ?_))
  obtain ⟨nonzero, f⟩ := h
  refine Runs.bind (Runs.mono (usingAbove v el (f.1.symm ▸ ha) nonzero) fun _ t ht => ?_)
  obtain ⟨rfl, g⟩ := ht
  simp only [Bool.not_false, ite_true, pure_bind]
  have frame := f.trans g
  have hel' : t.regs.PSTATE.EL = EL0 := by rw [frame.1, hel]
  refine Runs.bind (Runs.mono
    (show Runs (AArch64_GenerateDebugExceptions ()) t (fun _ u => Frame t u) from by
      unfold AArch64_GenerateDebugExceptions
      refine Runs.bind (Runs.mono
        (currentSec t hel' (frame.1.symm ▸ ha) (frame.1.symm ▸ hv)) fun _ w hw => ?_)
      obtain ⟨rfl, fw⟩ := hw
      refine Runs.bind ⟨w.regs.PSTATE, w, rfl, ?_⟩
      refine Runs.bind ⟨w.regs.PSTATE, w, rfl, ?_⟩
      have we : w.regs.PSTATE.EL = EL0 := by rw [fw.1, hel']
      rw [we]
      exact Runs.regsFrameOk
        (generateFromAny t (frame.1.symm ▸ ha) _ _) fw.1 fun _ _ g => fw.trans g)
    fun _ u hf => ?_)
  have fromStart := frame.trans hf
  refine Runs.ite (fun _ => ?_) (fun _ => ?_)
  · refine Runs.bind ⟨Register.MDSCR_EL1.get u.regs, u, rfl, ?_⟩
    have disabled : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1 := by
      rw [fromStart.1, off]
    dsimp only
    rw [disabled]
    refine Runs.pure ?_
    simp only [BitVec.reduceBEq, Bool.false_eq_true, Bool.not_false, ite_false, ite_true, pure_bind]
    exact Runs.bind ⟨(), _, rfl, Runs.pure (setStepFrame fromStart)⟩
  · refine Runs.pure ?_
    simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true, pure_bind]
    exact Runs.bind ⟨(), _, rfl, Runs.pure (setStepFrame fromStart)⟩


end IsaWitness.Std.UserView
