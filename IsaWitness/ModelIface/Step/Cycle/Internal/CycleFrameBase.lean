/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

theorem cycleInv_stepReady {P I E : State → Prop} (h : CycleInv P I E) {s : State} (entry : I s) :
    StepReady s := by
  obtain ⟨off, user, cycle, btt, _⟩ := (cycleInv_iff P I E).1 h
  exact ⟨off s entry, user s entry, cycle s entry, btt s entry⟩

private theorem same_trans {s t u : State} (h : Same s t) (j : Same t u) : Same s u :=
  ⟨j.1.trans h.1, j.2.1.trans h.2.1, j.2.2.1.trans h.2.2.1, j.2.2.2.trans h.2.2.2⟩

private theorem answers_of_same {α : Type} {q : SailM α} {s t : State} {a : α}
    (h : Same s t) (aS : Debug.Answers q s a) : Debug.Answers q t a :=
  fun u hu => aS u (same_trans h hu)

/-- The cycle readiness components only observe registers, memory, tags and events. -/
theorem stepReady_of_same {s t : State} (h : Same s t) (ready : StepReady s) : StepReady t := by
  obtain ⟨word, readWord, hde, tda, status⟩ := ready.off.noHalt.edscr
  refine ⟨⟨?_, ⟨⟨word, answers_of_same h readWord, hde, tda, status⟩,
    answers_of_same h ready.off.noHalt.edeccr, ?_⟩, answers_of_same h ready.off.speOff, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [h.1] using ready.off.mdscr
  · simpa only [h.1] using ready.off.noHalt.edecr
  · simpa only [h.1] using ready.off.speIdle
  · simpa only [h.1] using answers_of_same h ready.off.brbeOff
  · simpa only [h.1] using ready.user.el0
  · simpa only [h.1] using ready.user.aarch64
  · simpa only [h.1] using ready.user.noAArch32Above
  · simpa only [h.1] using ready.user.securityEncoding
  · simpa only [h.1] using ready.user.aa64el0
  · simpa only [h.1] using ready.user.pmuCounters
  · simpa only [h.1] using ready.cycle
  · simpa only [h.1] using ready.btt

/-- The request draws and the halted query leave the state unchanged. -/
theorem cycleDraws_state {s t : State} {req : InterruptReq}
    (h : cycleDraws s = .ok req t) : t = s := by
  unfold cycleDraws at h
  simp only [undefined_InterruptReq, undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    halted_run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    EStateM.Result.ok.injEq] at h
  exact h.2.symm

theorem cycleDraws_pres {I : State → Prop} {s t : State} {req : InterruptReq} (entry : I s)
    (h : cycleDraws s = .ok req t) : I t := cycleDraws_state h ▸ entry

theorem userFetchAddr_run (s : State) (a64 : s.regs.PSTATE.nRW = 0#1) :
    userFetchAddr s = .ok s.regs._PC
      {s with regs := {s.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true}} := by
  have key (u : State) : (ThisInstrAddr 64 : SailM (BitVec 64)) u = .ok u.regs._PC u := by
    rw [thisInstrAddr64_ok]
    congr 1
    simp [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, Sail.Int.toNatChecked]
    first | (ext i hi; simp [hi]) | (apply BitVec.eq_of_toNat_eq; simp) | rfl
  unfold userFetchAddr
  have hb : (((Register.PSTATE.get s.regs).nRW == 1#1) = true) = False := by simp [a64]
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, pure, EStateM.pure, hb,
    ite_false, writeReg, PreSail.writeReg, key]
  rfl


end IsaWitness.Std.UserView
end
