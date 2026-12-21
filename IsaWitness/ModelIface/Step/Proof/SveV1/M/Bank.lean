/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleExecuteFrames.Defs
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Memory
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.Cycle.Interface.Boundary

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Translate.Proof Mem Regime SimdAccess
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable [IsaWitness.ModelIface.Step.StepFacts]

private def saved (s : State) := (s.regs._PC, s.regs.PSTATE.EL, s.regs.bank_BitVec_64)

private theorem itAdvance_run (s : State) :
    Runs (AArch32_ITAdvance ()) s (fun _ t => saved t = saved s) := by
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
    Runs coreAdvance s (fun _ t => saved t = saved s) := by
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
        Runs.pure (P := fun _ t => saved t = saved s) rfl⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) s
          (fun _ t => saved t = saved s))

private def corePC : SailM Unit := do
  writeReg Register.BTypeNext 0#2
  let tookBranch ← readReg Register.__BranchTaken
  if !tookBranch then
    let pc ← readReg Register._PC
    let bytes ← ThisInstrLength ()
    writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int bytes 8)) 63 0)
  else pure ()
  coreAdvance

private theorem corePC_run (s : State) (branch : s.regs.__BranchTaken = true) :
    Runs corePC s (fun _ t => saved t = saved s) := by
  let start : State := {s with regs := {s.regs with BTypeNext := 0#2}}
  unfold corePC
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨start.regs.__BranchTaken, start, rfl, ?_⟩
  apply Runs.ite
  · intro h
    change (!s.regs.__BranchTaken) = true at h
    rw [branch] at h
    contradiction
  · intro _
    simpa only [pure_bind] using (Runs.mono (coreAdvance_run start)
      fun _ _ eq => (show saved _ = saved s from eq))

private theorem userEndCore_run (s : State) (branch : s.regs.__BranchTaken = true) :
    Runs userEndCore s (fun _ t => saved t = saved s) := by
  let start : State := {s with regs := Register.InGuardedPage.set false s.regs}
  unfold userEndCore
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨_, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let t : State := {start with regs := {start.regs with PSTATE :=
      {start.regs.PSTATE with BTYPE := start.regs.BTypeNext}}}
    exact Runs.bind ⟨(), t, rfl, Runs.mono (corePC_run t branch) fun _ _ eq => eq⟩
  · intro _
    exact Runs.mono (corePC_run start branch) fun _ _ eq => eq

source_projection_frame advanceSoftwareStepBank : SSAdvance () using saved

open IsaWitness.Std.Kit.Core.ObservationFrame


open IsaWitness.Std.UserView.CycleExecuteFrames
theorem takenBank {u final : State} (idle : Register.SPESampleInFlight.get u.regs = false)
    (branch : u.regs.__BranchTaken = true) (done : userEnd u = .ok () final) :
    final.regs._PC = u.regs._PC ∧ final.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 := by
  change StepInt.userEnd u = .ok () final at done
  obtain ⟨a,y,core,frame⟩ := userEndCore_run u branch
  cases a
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) y =
      .ok y.regs.ShouldAdvanceSS y := rfl
  rw [userEnd_eq_core] at done
  simp only [bind,EStateM.bind,Debug.Off.spePost_idle_run u idle,core,read] at done
  have last : saved final = saved y := by
    split at done
    · have h := advanceSoftwareStepBank y
      rw [done] at h
      exact h
    · cases done
      rfl
  have all := last.trans frame
  simpa only [saved, Prod.mk.injEq] using all

theorem takenEsr {u final : State} (idle : Register.SPESampleInFlight.get u.regs = false)
    (branch : u.regs.__BranchTaken = true) (done : userEnd u = .ok () final) :
    Release.Boundary.entryEsr final = Release.Boundary.entryEsr u := by
  obtain ⟨_, level, bank⟩ := takenBank idle branch done
  unfold Release.Boundary.entryEsr
  rw [bank, level]

end IsaWitness.Std.SveV1
