/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Cycle.Internal.CycleProfilingLevel
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import all IsaWitness.Std.Arch.Translate.Internal.Run

import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleLatchedNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def observedRegs (s : State) := (s.regs.gpr,s.regs._P,s.regs._Z)

private theorem itAdvance_run (s : State) :
    Runs (AArch32_ITAdvance ()) s (fun _ t => observedRegs t = observedRegs s) := by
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
    Runs coreAdvance s (fun _ t => observedRegs t = observedRegs s) := by
  unfold coreAdvance
  refine Runs.bind ⟨s.regs.ShouldAdvanceIT, s, rfl, ?_⟩
  apply Runs.ite
  · intro _
    refine Runs.bind ?_
    exact Runs.mono (itAdvance_run s) fun _ t frame =>
      Runs.bind ⟨t.regs.ShouldAdvanceSS, t, rfl, Runs.pure frame⟩
  · intro _
    simpa only [pure_bind] using
      (Runs.bind ⟨s.regs.ShouldAdvanceSS, s, rfl, Runs.pure (P := fun _ t => observedRegs t = observedRegs s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s (fun _ t => observedRegs t = observedRegs s))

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
    Runs corePC s (fun _ t => observedRegs t = observedRegs s) := by
  let start : State := {s with regs := {s.regs with BTypeNext := 0#2}}
  unfold corePC
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨start.regs.__BranchTaken, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let bits : Int := if start.regs.__ThisInstrEnc == __InstrEnc.__T16 then 16 else 32
    let va : BitVec 64 := Sail.BitVec.extractLsb (BitVec.addInt start.regs._PC (fdiv_int bits 8)) 63 0
    let u : State := {start with regs := {start.regs with _PC := va}}
    refine Runs.bind ⟨start.regs._PC, start, rfl, ?_⟩
    refine Runs.bind ⟨bits, start, rfl, ?_⟩
    exact Runs.bind ⟨(), u, rfl, Runs.mono (coreAdvance_run u) fun _ _ eq => eq⟩
  · intro _
    simpa only [pure_bind] using (Runs.mono (coreAdvance_run start)
      fun _ _ eq => (show observedRegs _ = observedRegs s from eq))

private theorem userEndCore_run (s : State) :
    Runs userEndCore s (fun _ t => observedRegs t = observedRegs s) := by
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

source_projection_frame advanceSoftwareStepRegs : SSAdvance () using observedRegs

open IsaWitness.Std.Kit.Core.ObservationFrame


open IsaWitness.Std.UserView.CycleExecuteFrames
theorem sve_retired_regs {t u final : State} (phase : CycleExecReady t)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u) (done : userEnd u = .ok () final) :
    final.regs.gpr = t.regs.gpr ∧ final.regs._P = t.regs._P ∧ final.regs._Z = t.regs._Z := by
  have step := ((cycleExecReady_iff t).1 phase).1
  have stable : SetupStable (fun r => (r.gpr,r._P,r._Z)) :=
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  have first : observedRegs u = observedRegs t := setup_pmu stable step _ pmu
  obtain ⟨v,retired,hstep,cfg⟩ := pmu_ready_config t step PMU_EVENT_INST_RETIRED
  rw [pmu] at retired
  cases retired
  have endReady := exec_to_end (s := u)
    ⟨hstep,nonSecure_of_config cfg ((cycleExecReady_iff t).1 phase).2⟩
  have idle := ((cycleEpilogueReady_iff u).1 endReady).1
  obtain ⟨a,y,core,frame⟩ := userEndCore_run u
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y = .ok y.regs.ShouldAdvanceSS y := rfl
  rw [userEnd_eq_core] at done
  simp only [bind,EStateM.bind,Debug.Off.spePost_idle_run u idle,core,read] at done
  have last : observedRegs final = observedRegs y := by
    split at done
    · have h := advanceSoftwareStepRegs y
      rw [done] at h
      exact h
    · cases done
      rfl
  have all := last.trans (frame.trans first)
  simpa only [observedRegs,Prod.mk.injEq] using all

end IsaWitness.Chip.GB10
end
