/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProfilingLevel
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView

set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def exceptionLevel (s : State) := s.regs.PSTATE.EL

private theorem itAdvance_run (s : State) :
    Runs (AArch32_ITAdvance ()) s (fun _ t => exceptionLevel t = exceptionLevel s) := by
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
    Runs coreAdvance s (fun _ t => exceptionLevel t = exceptionLevel s) := by
  unfold coreAdvance
  refine Runs.bind ⟨s.regs.ShouldAdvanceIT, s, rfl, ?_⟩
  apply Runs.ite
  · intro _
    refine Runs.bind ?_
    exact Runs.mono (itAdvance_run s) fun _ t frame =>
      Runs.bind ⟨t.regs.ShouldAdvanceSS, t, rfl, Runs.pure frame⟩
  · intro _
    simpa only [pure_bind] using
      (Runs.bind ⟨s.regs.ShouldAdvanceSS, s, rfl, Runs.pure (P := fun _ t => exceptionLevel t =
        exceptionLevel s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s (fun _ t => exceptionLevel t
          = exceptionLevel s))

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
    Runs corePC s (fun _ t => exceptionLevel t = exceptionLevel s) := by
  let start : State := {s with regs := {s.regs with BTypeNext := 0#2}}
  unfold corePC
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨start.regs.__BranchTaken, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let bits : Int := if start.regs.__ThisInstrEnc == __InstrEnc.__T16 then 16 else 32
    let va : BitVec 64 := Sail.BitVec.extractLsb (BitVec.addInt start.regs._PC (fdiv_int bits 8))
      63 0
    let u : State := {start with regs := {start.regs with _PC := va}}
    refine Runs.bind ⟨start.regs._PC, start, rfl, ?_⟩
    refine Runs.bind ⟨bits, start, rfl, ?_⟩
    exact Runs.bind ⟨(), u, rfl, Runs.mono (coreAdvance_run u) fun _ _ eq => eq⟩
  · intro _
    simpa only [pure_bind] using (Runs.mono (coreAdvance_run start)
      fun _ _ eq => (show exceptionLevel _ = exceptionLevel s from eq))

private theorem userEndCore_run (s : State) :
    Runs userEndCore s (fun _ t => exceptionLevel t = exceptionLevel s) := by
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

source_projection_frame advanceSoftwareStepLevel : SSAdvance () using exceptionLevel

open IsaWitness.Std.Kit.Core.ObservationFrame

private theorem endCoreLevel : Preserves exceptionLevel userEndCore := by
  intro s
  obtain ⟨_, t, actual, frame⟩ := userEndCore_run s
  rw [actual]
  exact frame

private theorem userEnd_level : Preserves exceptionLevel userEnd := by
  rw [userEnd_eq_core]
  apply bind_preserves exceptionLevel _ _ profileEndLevel
  intro _
  apply bind_preserves exceptionLevel _ _ endCoreLevel
  intro _
  apply bind_preserves exceptionLevel (readReg Register.ShouldAdvanceSS) _
  · intro s
    rfl
  · intro flag
    cases flag
    · exact pure_preserves exceptionLevel ()
    · exact advanceSoftwareStepLevel

/-- The complete cycle epilogue preserves EL on successful and error outcomes. -/
theorem userEnd_preservesEL (s : State) :
    (stateOf (userEnd s)).regs.PSTATE.EL = s.regs.PSTATE.EL :=
  userEnd_level s


end IsaWitness.Std.UserView
end
