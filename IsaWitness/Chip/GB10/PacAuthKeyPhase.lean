/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.PacAuthPhase
import all IsaWitness.Chip.GB10.PacAuthKeyLiveness
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private def KeyPhase (result : EStateM.Result (Sail.Error exception) State (BitVec 64)) : Prop :=
  ∃ final, (∃ value, result = .ok value final ∧ CycleExecReady final) ∨
    (result = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final)

private theorem keyTail_phase (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber enable : BitVec 1)
    (trapEL3 : Bool) (site2 site3 : Nat) (s : State)
    (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    KeyPhase (keyContinue ptr modifier key keyNumber site2 site3 enable false trapEL3 s) := by
  have running := haltedAt_of_off ((cycleExecReady_iff s).1 phase).1.off
  unfold keyContinue
  by_cases disabled : (enable == 0#1) = true
  · exact ⟨s, Or.inl ⟨ptr, by simp only [disabled, ↓reduceIte, pure_apply], phase⟩⟩
  simp only [disabled]
  cases trapEL3
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact gb10_auth_vhe_framed ptr modifier key keyNumber s phase latch shape t1sz ns
  · obtain ⟨final, entered, epilogue⟩ := gb10_pacTrapEL3_epilogue s phase latch shape.hardware.full
    have gates := el3SddOff s running
    refine ⟨final, Or.inr ⟨?_, epilogue⟩⟩
    simp only [↓reduceIte, bind, EStateM.bind, gates.1, gates.2, entered, Bool.false_eq_true]

private theorem authFromControls_phase
    (hi lo : RegisterRef Regs (BitVec 64)) (site : Nat)
    (readEL1 readEL2 readEL3 : BitVec 64 → BitVec 1)
    (ptr modifier : BitVec 64) (keyNumber : BitVec 1) (site2 site3 : Nat) (s : State)
    (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    KeyPhase (authFromControls hi lo site readEL1 readEL2 readEL3 ptr modifier keyNumber site2 site3 s) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  let a := bumpState site s
  let b := bumpState (site + 1) a
  let c := bumpState (site + 2) b
  obtain ⟨trap2, drawA⟩ := boolDraw_ok site s
  obtain ⟨trap3, drawB⟩ := boolDraw_ok (site + 1) a
  obtain ⟨enable, drawC⟩ := bitDraw_ok (site + 2) 1 b
  change (do let l ← ArmFull.occLabel site; undefined_bool_at l () : SailM Bool) s = .ok trap2 a at drawA
  change (do let l ← ArmFull.occLabel (site + 1); undefined_bool_at l () : SailM Bool) a = .ok trap3 b at drawB
  change (do let l ← ArmFull.occLabel (site + 2); undefined_bitvector_at l 1 : SailM (BitVec 1)) b = .ok enable c at drawC
  have cRegs : c.regs = s.regs := rfl
  obtain ⟨after, controls, regs⟩ := pacEl0Controls_run readEL1 readEL2 c (userCtx_congr user cRegs)
    (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
  have same := regs.trans cRegs
  unfold authFromControls
  rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
    readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0, keyControls_el0,
    Regime.bind_okS controls]
  exact keyTail_phase _ _ _ _ _ _ _ _ after (IsaWitness.Std.UserView.cycleExecReady_sameRegs same phase)
    (same.symm ▸ latch) (sameVheShape shape same) (same.symm ▸ t1sz) (same.symm ▸ ns)

theorem gb10_authKey_vhe_phase (keyA : Bool) (ptr modifier : BitVec 64) (s : State)
    (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    ∃ final, (∃ value, (if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s = .ok value final ∧ CycleExecReady final) ∨
      ((if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s =
        .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final) := by
  change KeyPhase ((if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s)
  cases keyA
  · simp only [Bool.false_eq_true, ↓reduceIte, authIB_factor]
    exact authFromControls_phase _ _ _ _ _ _ _ _ _ _ _ s phase latch shape t1sz ns
  · simp only [↓reduceIte, authIA_factor]
    exact authFromControls_phase _ _ _ _ _ _ _ _ _ _ _ s phase latch shape t1sz ns

end IsaWitness.Chip.GB10
end
