/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleNoMEDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.Cycle.Interface.SveV1.C
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogueLevel
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.CycleExecuteFrames
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
open IsaWitness.Std.UserView.LocAlg

private theorem ambientDetails {r q : Regs} (h : Footprint.restore CycleAmbient r q = r) :
    q._PC = r._PC ∧ q.__ThisInstrEnc = r.__ThisInstrEnc ∧ q.__BranchTaken = r.__BranchTaken := by
  have keep := congrArg (fun b : Regs => (b._PC, b.__ThisInstrEnc, b.__BranchTaken)) h
  simp only [CycleAmbient, Footprint.restore, List.foldl_cons, List.foldl_nil,
    Loc.copy, Prod.mk.injEq] at keep
  exact keep

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem retiredUser {decode : SailM Unit} {x t u final : State} {ep : State → Prop}
    (out : CycleOutcomeReady CycleExecReady ep (decode x)) (dec : decode x = .ok () t)
    (pmu : retireEvent t = .ok () u) (done : userEnd u = .ok () final) :
    final.regs.PSTATE.EL = EL0 := by
  rw [dec, cycleOutcomeReady_ok_iff] at out
  obtain ⟨_, event, step⟩ := pmu_ready t out.1 PMU_EVENT_INST_RETIRED
  unfold retireEvent at pmu
  rw [pmu] at event
  cases event
  have level := userEnd_preservesEL u
  change (stateOf (userEnd u)).regs.PSTATE.EL = _ at level
  rw [done] at level
  exact level.trans step.user.el0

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
      (Runs.bind ⟨s.regs.ShouldAdvanceSS, s, rfl, Runs.pure (P := fun _ t =>
        observedPc t = observedPc s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s
          (fun _ t => observedPc t = observedPc s))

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
    let va : BitVec 64 :=
      Sail.BitVec.extractLsb (BitVec.addInt start.regs._PC (fdiv_int bits 8)) 63 0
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

theorem retiredPc {t u final : State} (phase : CycleExecReady t)
    (enc : t.regs.__ThisInstrEnc = .__A64) (branch : t.regs.__BranchTaken = false)
    (pmu : retireEvent t = .ok () u) (done : userEnd u = .ok () final) :
    final.regs._PC = t.regs._PC + 4#64 := by
  unfold retireEvent at pmu
  obtain ⟨_, event, _, _, _, _, frame⟩ :=
    Debug.Off.pmu_quiet t phase.1.off phase.1.user PMU_EVENT_INST_RETIRED
  rw [pmu] at event
  cases event
  have keep := ambientDetails frame
  have pc := keep.1
  have a64 := keep.2.1.trans enc
  have clear := keep.2.2.trans branch
  obtain ⟨_, retired, step⟩ := pmu_ready t phase.1 PMU_EVENT_INST_RETIRED
  rw [pmu] at retired
  cases retired
  obtain ⟨a, y, core, advance⟩ := userEndCore_run u a64 clear
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y = .ok y.regs.ShouldAdvanceSS y :=
    rfl
  change StepInt.userEnd u = .ok () final at done
  rw [userEnd_eq_core] at done
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run u step.off.speIdle, core, read] at done
  have last : observedPc final = observedPc y := by
    split at done
    · have h := advanceSoftwareStepPc y
      rw [done] at h
      exact h
    · cases done
      rfl
  exact last.trans (advance.trans (congrArg (fun v : BitVec 64 => v + 4#64) pc))

end IsaWitness.Std.SveV1
