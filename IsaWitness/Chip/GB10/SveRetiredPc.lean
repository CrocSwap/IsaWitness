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
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def observedPc (s : State) := s.regs._PC

private theorem itAdvance_run (s : State) :
    Runs (AArch32_ITAdvance ()) s (fun _ t => observedPc t = observedPc s) := by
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
    Runs coreAdvance s (fun _ t => observedPc t = observedPc s) := by
  unfold coreAdvance
  refine Runs.bind ⟨s.regs.ShouldAdvanceIT, s, rfl, ?_⟩
  apply Runs.ite
  · intro _
    refine Runs.bind ?_
    exact Runs.mono (itAdvance_run s) fun _ t frame =>
      Runs.bind ⟨t.regs.ShouldAdvanceSS, t, rfl, Runs.pure frame⟩
  · intro _
    simpa only [pure_bind] using
      (Runs.bind ⟨s.regs.ShouldAdvanceSS, s, rfl, Runs.pure (P := fun _ t => observedPc t = observedPc s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s (fun _ t => observedPc t = observedPc s))

private def corePC : SailM Unit := do
  writeReg Register.BTypeNext 0#2
  let tookBranch ← readReg Register.__BranchTaken
  if !tookBranch then
    let pc ← readReg Register._PC
    let bytes ← ThisInstrLength ()
    writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int bytes 8)) 63 0)
  else pure ()
  coreAdvance

private theorem corePC_run (s : State) (enc : s.regs.__ThisInstrEnc = .__A64)
    (branch : s.regs.__BranchTaken = false) :
    Runs corePC s (fun _ t => observedPc t = observedPc s + 4#64) := by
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
    refine Runs.bind ⟨(), u, rfl, Runs.mono (coreAdvance_run u) fun _ _ eq => eq.trans ?_⟩
    have len : bits = 32 := by
      change (if s.regs.__ThisInstrEnc == __InstrEnc.__T16 then (16 : Int) else 32) = 32
      rw [enc]
      rfl
    change Sail.BitVec.extractLsb (BitVec.addInt s.regs._PC (fdiv_int bits 8)) 63 0 = _
    rw [len, show fdiv_int 32 8 = 4 by decide]
    change Sail.BitVec.extractLsb (s.regs._PC + BitVec.ofInt 64 4) 63 0 = s.regs._PC + 4#64
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb]
  · intro h
    change (!s.regs.__BranchTaken) ≠ true at h
    rw [branch] at h
    exact (h rfl).elim

private theorem userEndCore_run (s : State) (enc : s.regs.__ThisInstrEnc = .__A64)
    (branch : s.regs.__BranchTaken = false) :
    Runs userEndCore s (fun _ t => observedPc t = observedPc s + 4#64) := by
  let start : State := {s with regs := Register.InGuardedPage.set false s.regs}
  unfold userEndCore
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨_, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let t : State := {start with regs := {start.regs with PSTATE :=
      {start.regs.PSTATE with BTYPE := start.regs.BTypeNext}}}
    exact Runs.bind ⟨(), t, rfl, Runs.mono (corePC_run t enc branch) fun _ _ eq => eq⟩
  · intro _
    exact Runs.mono (corePC_run start enc branch) fun _ _ eq => eq

source_projection_frame advanceSoftwareStepPc : SSAdvance () using observedPc

open IsaWitness.Std.Kit.Core.ObservationFrame


open IsaWitness.Std.UserView.CycleExecuteFrames
private def retiredDetails (s : State) := (s.regs._PC,s.regs.__ThisInstrEnc,s.regs.__BranchTaken)
source_projection_frame pmu_details : fun (e : BitVec 16) => PMUEvent e using retiredDetails

theorem sve_retired_pc {t u final : State} (phase : CycleExecReady t)
    (enc : ThisInstrA64 t.regs) (branch : t.regs.__BranchTaken = false)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u) (done : userEnd u = .ok () final) :
    final.regs._PC = t.regs._PC + 4#64 := by
  have step := ((cycleExecReady_iff t).1 phase).1
  have first : (u.regs._PC,u.regs.__ThisInstrEnc,u.regs.__BranchTaken) =
      (t.regs._PC,t.regs.__ThisInstrEnc,t.regs.__BranchTaken) :=
    success_projection retiredDetails _ (pmu_details PMU_EVENT_INST_RETIRED) t u () pmu
  simp only [Prod.mk.injEq] at first
  obtain ⟨v,retired,hstep,cfg⟩ := pmu_ready_config t step PMU_EVENT_INST_RETIRED
  rw [pmu] at retired
  cases retired
  have endReady := exec_to_end (s := u)
    ⟨hstep,nonSecure_of_config cfg ((cycleExecReady_iff t).1 phase).2⟩
  have idle := ((cycleEpilogueReady_iff u).1 endReady).1
  obtain ⟨a,y,core,frame⟩ := userEndCore_run u (first.2.1.trans (thisInstrA64_iff.mp enc)) (first.2.2.trans branch)
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y = .ok y.regs.ShouldAdvanceSS y := rfl
  rw [userEnd_eq_core] at done
  simp only [bind,EStateM.bind,Debug.Off.spePost_idle_run u idle,core,read] at done
  have last : observedPc final = observedPc y := by
    split at done
    · have h := advanceSoftwareStepPc y
      rw [done] at h
      exact h
    · cases done
      rfl
  exact last.trans (frame.trans (congrArg (fun pc : BitVec 64 => pc + 4#64) first.1))

end IsaWitness.Chip.GB10
end
