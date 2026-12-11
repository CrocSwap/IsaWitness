/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady

import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Agreement.Internal.CycleReads

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- All cycle-control reads of PSTATE on this path use EL and nRW. -/
theorem cycleExecReady_pstate (s : State) (p : ProcState) (phase : CycleExecReady s) :
    let ps := {p with EL := s.regs.PSTATE.EL, nRW := s.regs.PSTATE.nRW}
    CycleExecReady {s with regs := {s.regs with PSTATE := ps}} := by
  let ps := {p with EL := s.regs.PSTATE.EL, nRW := s.regs.PSTATE.nRW}
  let t := {s with regs := {s.regs with PSTATE := ps}}
  have preserved : Agree FlagQuery.branchReads s.regs t.regs := by
    intro l member
    simp only [FlagQuery.branchReads, regimeReads, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at member
    calc
      l.copy s.regs t.regs = l.copy t.regs t.regs := by
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      _ = _ := LocAlg.copy_self _ _
  have profiler := actionRequires_run (FlagQuery.statisticalProfilingQuery ()) (V := FlagQuery.branchReads) (fun _ h => h)
  have branch := actionRequires_run (FlagQuery.branchRecordAllowedQuery s.regs.PSTATE.EL) (V := FlagQuery.branchReads) (fun _ h => h)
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


end IsaWitness.Std.UserView
end
