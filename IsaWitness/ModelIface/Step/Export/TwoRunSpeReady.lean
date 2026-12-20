/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
import IsaWitness.ModelIface.Step.Cycle.Internal.S3StepReadyRegs
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

public noncomputable section
namespace IsaWitness.Export.TwoRunSpeReady
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.S3StepReadyRegs
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]

/-- A taken branch may clear the previous-address validity flag. Neither profiling
query reads this flag, even though the coarse branch footprint includes it. -/
theorem ofAgree {s : State} {r : Regs} (entry : CycleExecReady s) (btt : BttNotReset r)
    (keep : ∀ l ∈ S3Narrow.branchReads ++ readyEqLocs,
      (Loc.bBool .SPESamplePreviousBranchAddressValid).overlaps l = false →
      l.copy s.regs r = r) : CycleExecReady {s with regs := r} := by
  let flag := Loc.bBool .SPESamplePreviousBranchAddressValid
  let t : State := {s with regs := flag.copy r s.regs}
  have fr : Footprint.Frames [flag] (flag.copy r) := by
    intro a
    change flag.copy a (flag.copy r a) = a
    rw [copy_dst, copy_self]
  have ag : Agree cleanBranchReads s.regs t.regs := by
    have dis : cleanBranchReads.all (fun l => !overlap l flag) = true := by decide +kernel
    intro l hl
    exact agreeAt_symm (frames_unchanged fr (l := l) (by
      intro k hk
      rw [List.mem_singleton.mp hk]
      simpa using List.all_eq_true.mp dis l hl) s.regs)
  have h := entry.1
  obtain ⟨word, readWord, hde, tda, status⟩ := h.off.noHalt.edscr
  have origin : Exception.Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, before, _⟩ := readWord s origin
  rw [hRun.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have readWordT : Debug.Answers (EDSCR_read ()) t word := by
    rw [← decoded]
    exact hCfg.edscr_answers t
  have ede : Debug.Answers (EDECCR_read ()) t 0#32 := by
    obtain ⟨_, r1, _⟩ := hCfg.edeccr_answers s s origin
    obtain ⟨_, r2, _⟩ := h.off.noHalt.edeccr s origin
    rw [r1] at r2
    have zero : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
      (EStateM.Result.ok.inj r2).1
    rw [← zero]
    exact hCfg.edeccr_answers t
  have off : Debug.Off t := ⟨h.off.mdscr,
    ⟨⟨word, readWordT, hde, tda, status⟩, ede, h.off.noHalt.edecr⟩,
    answers_of_clean_agree (statisticalProfiling_clean ()) (CycleReads.sp_keep ()) ag h.off.speOff,
    h.off.speIdle, answers_of_clean_agree (branchRecordAllowed_clean _) (br_keep_rr _) ag h.off.brbeOff⟩
  have ready : CycleExecReady t :=
    ⟨⟨off, ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, entry.2⟩
  apply IsaWitness.ModelIface.Step.S3ExecSet.cycleExecReady_of_agree_pf (s := t) (r := r) _ btt ready
  intro l hl
  by_cases eq : l = flag
  · subst l
    exact (copy_src flag r s.regs r).trans (copy_self flag r)
  · have dis : ∀ k ∈ [flag], overlap l k = false := by
      intro k hk
      rw [List.mem_singleton.mp hk]
      have same : overlap l flag = (l == flag) := by cases l <;> rfl
      exact same.trans (beq_eq_false_iff_ne.mpr eq)
    have sep : flag.overlaps l = false := by
      change (flag == l) = false
      exact beq_eq_false_iff_ne.mpr (Ne.symm eq)
    exact agreeAt_trans (frames_unchanged fr dis s.regs) (keep l hl sep)

end IsaWitness.Export.TwoRunSpeReady
