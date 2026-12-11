/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Fetch.FetchControl
public import IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.UserView.Fetch.Internal.FetchPrelude
import all IsaWitness.Std.Arch.Fetch.FetchControl
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.UserView.Fetch.Internal.FetchPrelude
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame

/-!
# The A64 EL0 software-step check in any security state

`UserView.checkSoftwareStep_off` is stated for the NonSecure state. The S4 alignment branch is stated
under `UserReadyCycle` alone, which fixes no security state. This module proves the same frame for
every security state: with `MDSCR_EL1.SS = 0` the check only queries the debug routing (all reads)
and clears the per-instruction step latch.
-/

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

public section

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
  refine Runs.bind (Runs.mono (show Runs (AArch64_GenerateDebugExceptions ()) t (fun _ u => Frame t u) from by
      unfold AArch64_GenerateDebugExceptions
      refine Runs.bind (Runs.mono (currentSec t hel' (frame.1.symm ▸ ha) (frame.1.symm ▸ hv)) fun _ w hw => ?_)
      obtain ⟨rfl, fw⟩ := hw
      refine Runs.bind ⟨w.regs.PSTATE, w, rfl, ?_⟩
      refine Runs.bind ⟨w.regs.PSTATE, w, rfl, ?_⟩
      have we : w.regs.PSTATE.EL = EL0 := by rw [fw.1, hel']
      rw [we]
      exact Runs.regsFrameOk (generateFromAny t (frame.1.symm ▸ ha) _ _) fw.1 fun _ _ g => fw.trans g)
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

/-- The A64 EL0 IFETCH descriptor is produced in every security state. -/
theorem ifetchAcc_some_anySecurity {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs) :
    ∃ a, ifetchAcc s = some a := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok (security0 s.regs) u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel, genMpamIFetch_run _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl⟩

/-- **Misaligned fetch cut.** At A64 EL0 with software step off, in any security state, a
misaligned PC makes `__FetchInstr` reach `AArch64_PCAlignmentFault ()` right after the
descriptor and the step check, at a state whose registers differ from `s` only in
`BTypeCompatible` and `__InstructionStep`. -/
theorem fetchInstr_pcAlignment_cut (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hmis : s.regs._PC.toNat % 4 ≠ 0) :
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) } u ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_PCAlignmentFault () >>= k) u := by
  obtain ⟨acc, hacc⟩ := ifetchAcc_some_anySecurity hel h32 h64 hn valid
  obtain ⟨a, created, create, hsame, descFrame, -, -, -⟩ := ifetchAcc_run hacc
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off_anySecurity afterBit
    (by rw [regsBit]; exact hel) (by rw [regsBit]; exact h32) (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact off)
  let stops (result : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :=
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) } u ∧
      result = (AArch64_PCAlignmentFault () >>= k) u
  change stops ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
  unfold __FetchInstr
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet (P := stops) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  rw [IsaWitness.Std.Regime.bind_okS create]
  rw [IsaWitness.Std.Regime.bind_okS (show SetBTypeCompatible false created = .ok () afterBit from rfl)]
  refine result_after_ok (P := stops) step fun _ u hu => ?_
  have frame : Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) } u := by
    have pre : Frame { s with regs := (Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) }
        { afterBit with regs := Register.__InstructionStep.set false afterBit.regs } :=
      ⟨congrArg (fun r => Register.__InstructionStep.set false (Register.BTypeCompatible.set false r)) descFrame.1,
        descFrame.2⟩
    exact pre.trans hu
  have uRW : u.regs.PSTATE.nRW = 0#1 := by rw [frame.1]; exact hn
  have uPC : u.regs._PC = s.regs._PC := by rw [frame.1]; rfl
  rw [IsaWitness.Std.Regime.bind_okS (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl)]
  simp only [uRW, beq_self_eq_true, ite_true]
  have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb u.regs._PC 1 0) : BitVec 2) ≠ 0#2 := by
    intro h
    apply hmis
    have := congrArg BitVec.toNat h
    rw [castWidth_toNat _ rfl, sextract_toNat] at this
    rw [← uPC]
    simpa using this
  have mis : AArch64_CheckPCAlignment () u = AArch64_PCAlignmentFault () u := by
    unfold AArch64_CheckPCAlignment
    simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run, bne_iff_ne, ne_eq, low,
      not_false_eq_true, decide_true, ite_true]
  exact ⟨u, _, frame, bind_eq_of_run_eq mis _⟩

end


end IsaWitness.Std.UserView
