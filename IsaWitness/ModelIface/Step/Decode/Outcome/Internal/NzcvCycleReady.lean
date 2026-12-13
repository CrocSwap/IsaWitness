/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

import IsaWitness.ModelIface.Step.Agreement.Internal.FlagQueryAgreement
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem flagQueryAnswers {α : Type} {reads : List Loc} {p : SailM α} {s t : State} {a : α}
    (action : ActionAgreement reads SameNonRegs p)
    (query : CycleReads.RegisterQuery p)
    (frame : Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Exception.rmte p)
    (agree : Agree reads s.regs t.regs) (answer : Debug.Answers p s a) :
    Debug.Answers p t a := by
  intro u same
  let origin : State := {u with regs := s.regs}
  have originAnswer : Debug.Answers p origin a :=
    CycleReads.answers_same_regs (s := s) (t := origin) query frame rfl answer
  obtain ⟨v, actual, _⟩ := originAnswer origin ⟨rfl, rfl, rfl, rfl⟩
  have related : Agree reads origin.regs u.regs := by
    rw [same.1]
    exact agree
  have outcome := action origin u related rfl
  rw [actual] at outcome
  cases h : p u with
  | error e failed =>
    rw [h] at outcome
    exact False.elim outcome
  | ok value finish =>
    rw [h] at outcome
    have observed := Kit.Core.ObservationFrame.success_projection
      IsaWitness.Std.Exception.rmte p frame u finish value h
    have kept : IsaWitness.Std.Exception.Drive.Same u finish := by
      simpa only [IsaWitness.Std.Exception.Drive.Same, IsaWitness.Std.Exception.rmte,
                  Prod.mk.injEq] using observed
    exact ⟨finish, outcome.1 ▸ h, kept⟩

private theorem flagsCycleReady (s : State) (flags : BitVec 4) (phase : CycleExecReady s)
    {reads : List Loc}
    (preserved : Agree reads s.regs (Forms.AddSubImm.setNZCV flags s.regs))
    (profiler : ActionAgreement reads SameNonRegs (StatisticalProfilingEnabled ()))
    (branch : ActionAgreement reads SameNonRegs (BranchRecordAllowed s.regs.PSTATE.EL)) :
    CycleExecReady {s with regs := Forms.AddSubImm.setNZCV flags s.regs} := by
  let t := {s with regs := Forms.AddSubImm.setNZCV flags s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    flagQueryAnswers profiler (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) preserved h.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) t false :=
    flagQueryAnswers branch (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) preserved h.off.brbeOff
  obtain ⟨u', raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  exact (cycleExecReady_iff t).2
    ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
       spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
       h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩


/-- An architectural NZCV write preserves execution-phase readiness. The
profiling and branch queries read the EL and execution mode, independently of
the four condition flags. -/
theorem cycleExecReady_nzcv (s : State) (flags : BitVec 4) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Forms.AddSubImm.setNZCV flags s.regs} := by
  apply flagsCycleReady s flags phase (reads := FlagQuery.branchReads)
  · have disjoint : FlagQuery.branchReads.all (fun l => !LocAlg.overlap l .nzcv) = true := by
      decide +kernel
    intro l member
    have separate : LocAlg.overlap l .nzcv = false := by
      have checked := List.all_eq_true.mp disjoint l member
      cases h : LocAlg.overlap l .nzcv <;> simp_all
    let changed := Forms.AddSubImm.setNZCV flags s.regs
    change l.copy s.regs (Loc.nzcv.copy changed s.regs) = Loc.nzcv.copy changed s.regs
    rw [LocAlg.copy_comm _ _ separate, LocAlg.copy_self]
  · exact actionRequires_run (FlagQuery.statisticalProfilingQuery ()) (fun _ h => h)
  · exact actionRequires_run (FlagQuery.branchRecordAllowedQuery _) (fun _ h => h)

/-- A checked execute footprint containing only NZCV, SEE and X registers
preserves the execution-phase controls. -/
theorem cycleExecReady_nzcvFrames (fp : Footprint) (s : State) (update : Regs → Regs)
    (phase : CycleExecReady s)
    (safe : ∀ l ∈ fp, l = .nzcv ∨ l = .bInt .SEE ∨ ∃ d, l = .gpr d)
    (distinct : fp.Pairwise (fun l l' => LocAlg.overlap l l' = false)) (frame : fp.Frames update) :
    CycleExecReady {s with regs := update s.regs} := by
  have applied : fp.restore (update s.regs) s.regs = update s.regs := by
    calc
      _ = fp.restore (update s.regs) (fp.restore s.regs (update s.regs)) :=
        congrArg (fp.restore (update s.regs)) (frame s.regs).symm
      _ = _ := by rw [Exception.restore_restore _ distinct, Exception.restore_self]
  rw [← applied]
  suffices ∀ (target : State) (values : Regs), CycleExecReady target →
      CycleExecReady {target with regs := fp.restore values target.regs} by
    exact this s (update s.regs) phase
  clear applied frame phase update s distinct
  induction fp with
  | nil => intro _ _ phase; exact phase
  | cons l ls ih =>
    intro s values phase
    have next : CycleExecReady {s with regs := l.copy values s.regs} := by
      rcases safe l (List.Mem.head _) with rfl | plain
      · let flags := values.PSTATE.N +++ values.PSTATE.Z +++ values.PSTATE.C +++ values.PSTATE.V
        have eq : Loc.nzcv.copy values s.regs = Forms.AddSubImm.setNZCV flags s.regs := by
          simp [flags, Loc.copy, Forms.AddSubImm.setNZCV, Sail.BitVec.extractLsb]
          have fields : ∀ n z c v : BitVec 1,
              let bits := n +++ z +++ c +++ v
              n = BitVec.extractLsb 3 3 bits ∧ z = BitVec.extractLsb 2 2 bits ∧
                c = BitVec.extractLsb 1 1 bits ∧ v = BitVec.extractLsb 0 0 bits := by decide +kernel
          exact fields _ _ _ _
        rw [eq]
        exact cycleExecReady_nzcv s flags phase
      · have btt : BttNotReset (l.copy values s.regs) := by
          rcases plain with rfl | ⟨_, rfl⟩ <;> exact ((cycleExecReady_iff s).1 phase).1.btt
        exact cycleExecReady_decoderData s values l
          (plain.elim Or.inl (fun gpr => Or.inr (Or.inl gpr))) phase btt
    exact ih (fun k mem => safe k (List.Mem.tail l mem)) _ values next


end IsaWitness.Std.UserView
