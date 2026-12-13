/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEndRoute
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The model's epilogue after a retired instruction or a taken exception. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The debug-routing facts used when the step-advance flag is set. -/
def CycleEndRouting (s : State) : Prop :=
  featureAt s.regs .FEAT_RME = false ∧
  haveEL s.regs EL3 = true ∧
  _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
  noAArch32Above s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true ∧
  (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
  _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1

theorem cycleEndRouting_iff (s : State) : CycleEndRouting s ↔
  (featureAt s.regs .FEAT_RME = false ∧
    haveEL s.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
    noAArch32Above s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true ∧
    (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) := Iff.rfl

/-- The sample and software-step readiness required by the actual epilogue. -/
def CycleEpilogueReady (s : State) : Prop :=
  Register.SPESampleInFlight.get s.regs = false ∧
    (s.regs.ShouldAdvanceSS = true → CycleEndRouting s)

theorem cycleEpilogueReady_iff (s : State) : CycleEpilogueReady s ↔
    Register.SPESampleInFlight.get s.regs = false ∧
      (s.regs.ShouldAdvanceSS = true → CycleEndRouting s) := Iff.rfl

private def endControl (s : State) : Bool × Prop := (s.regs.ShouldAdvanceSS, CycleEndRouting s)

private theorem itAdvance_run (s : State) :
    Runs (AArch32_ITAdvance ()) s (fun _ t => endControl t = endControl s) := by
  unfold AArch32_ITAdvance
  refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
  apply Runs.ite
  · intro _
    exact ⟨(), _, rfl, rfl⟩
  · intro _
    exact ⟨(), _, rfl, rfl⟩

private def coreAdvance : SailM Unit := do
  let advance ← readReg Register.ShouldAdvanceIT
  if advance then AArch32_ITAdvance () else pure ()
  let _ ← readReg Register.ShouldAdvanceSS
  pure ()

private theorem coreAdvance_run (s : State) :
    Runs coreAdvance s (fun _ t => endControl t = endControl s) := by
  unfold coreAdvance
  refine Runs.bind ⟨s.regs.ShouldAdvanceIT, s, rfl, ?_⟩
  apply Runs.ite
  · intro _
    refine Runs.bind ?_
    exact Runs.mono (itAdvance_run s) fun _ t frame =>
      Runs.bind ⟨t.regs.ShouldAdvanceSS, t, rfl, Runs.pure frame⟩
  · intro _
    simpa only [pure_bind] using
      (Runs.bind ⟨s.regs.ShouldAdvanceSS, s, rfl,
                  Runs.pure (P := fun _ t => endControl t = endControl s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s
          (fun _ t => endControl t = endControl s))

private def corePC : SailM Unit := do
  writeReg Register.BTypeNext 0#2
  let tookBranch ← readReg Register.__BranchTaken
  if !tookBranch then
    let pc ← readReg Register._PC
    let bytes ← ThisInstrLength ()
    writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int bytes 8)) 63 0)
  else pure ()
  coreAdvance

private theorem corePC_run (s : State) :
    Runs corePC s (fun _ t => endControl t = endControl s) := by
  let start : State := {s with regs := {s.regs with BTypeNext := 0#2}}
  unfold corePC
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨start.regs.__BranchTaken, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let bits : Int := if start.regs.__ThisInstrEnc == __InstrEnc.__T16 then 16 else 32
    let va : BitVec 64 :=
      Sail.BitVec.extractLsb (BitVec.addInt start.regs._PC (fdiv_int bits 8)) 63 0
    let u : State := {start with regs := {start.regs with _PC := va}}
    refine Runs.bind ⟨start.regs._PC, start, rfl, ?_⟩
    refine Runs.bind ⟨bits, start, rfl, ?_⟩
    exact Runs.bind ⟨(), u, rfl, Runs.mono (coreAdvance_run u) fun _ _ eq => eq⟩
  · intro _
    simpa only [pure_bind] using (Runs.mono (coreAdvance_run start)
      fun _ _ eq => (show endControl _ = endControl s from eq))

private theorem userEndCore_run (s : State) :
    Runs userEndCore s (fun _ t => endControl t = endControl s) := by
  let start : State := {s with regs := Register.InGuardedPage.set false s.regs}
  unfold userEndCore
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨_, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let t : State := {start with regs := {start.regs with PSTATE :=
      {start.regs.PSTATE with BTYPE := start.regs.BTypeNext}}}
    exact Runs.bind ⟨(), t, rfl, Runs.mono (corePC_run t) fun _ _ eq => eq⟩
  · intro _
    exact Runs.mono (corePC_run start) fun _ _ eq => eq

theorem userEnd_ok {s : State} (idle : Register.SPESampleInFlight.get s.regs = false)
    (step : ∀ t, userEndCore s = .ok () t → t.regs.ShouldAdvanceSS = true →
      ∃ u, SSAdvance () t = .ok () u) :
    ∃ u, userEnd s = .ok () u := by
  rw [userEnd_eq_core]
  obtain ⟨v, t, core, _⟩ := userEndCore_run s
  cases v
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) t = .ok t.regs.ShouldAdvanceSS t :=
    rfl
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, core, read]
  split
  · exact step _ core ‹_›
  · exact ⟨_, rfl⟩

/-- The epilogue succeeds after either a normal instruction or a taken exception in a ready state.
    -/
theorem userEnd_ok_of_ready {s : State} (ready : CycleEpilogueReady s) :
    ∃ t, userEnd s = .ok () t := by
  obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff s).1 ready
  refine userEnd_ok idle fun t core enabled => ?_
  obtain ⟨v, u, result, frame⟩ := userEndCore_run s
  have equal := (EStateM.Result.ok.inj (result.symm.trans core)).2
  subst u
  have flag : t.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS := congrArg Prod.fst frame
  have config : CycleEndRouting t = CycleEndRouting s := congrArg Prod.snd frame
  have atEnd : CycleEndRouting t := config.symm ▸ step (flag.symm.trans enabled)
  obtain ⟨noRme, has3, ns, h32, h64, el2, off⟩ := (cycleEndRouting_iff t).1 atEnd
  obtain ⟨value, u, advanced, _⟩ := CycleEndRoute.ssAdvance_off_at t noRme has3 ns h32 h64 el2 off
  cases value
  exact ⟨u, advanced⟩

theorem userEnd_noModelError {s : State} (ready : CycleEpilogueReady s) : NoME userEnd s := by
  obtain ⟨u, ok⟩ := userEnd_ok_of_ready ready
  exact noME_of_ok ok

end IsaWitness.Std.UserView
end
