/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Kit.VectorResult
import IsaWitness.Std.Base.Draw

public section

/-! Projection facts for live vector-register and FPSR writes. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

theorem cycleExecReady_rc (s : State) (value : Vector (BitVec 64) 5) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.RC.set value s.regs} := by
  let t := {s with regs := Register.RC.set value s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree : Agree branchReads s.regs t.regs := by
    intro read member
    have allowed : branchReads.all (fun k => !LocAlg.overlap k (.field .RC)) = true := by decide +kernel
    have disjoint : LocAlg.overlap read (.field .RC) = false := by
      have checked := List.all_eq_true.mp allowed read member
      cases h : LocAlg.overlap read (.field .RC) <;> simp_all
    change read.copy s.regs ((Loc.field .RC).copy t.regs s.regs) = (Loc.field .RC).copy t.regs s.regs
    rw [LocAlg.copy_comm _ _ disjoint, LocAlg.copy_self]
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_readAgreement
      (actionRequires_run (statisticalProfilingQuery ()) (fun _ hl => hl))
      (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) agree h.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) t false :=
    answers_of_readAgreement (branchRecordAllowed_agreement (fun _ hl => hl) _)
      (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) agree h.off.brbeOff
  obtain ⟨u', raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
      rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := by
      rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩


theorem cycleExecReady_of_authFrame (s t : State) (phase : CycleExecReady s)
    (restored : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) : CycleExecReady t := by
  have same : t.regs = Register.RC.set (Register.RC.get t.regs) s.regs := by
    rw [← restored]
    rfl
  exact IsaWitness.Std.UserView.cycleExecReady_sameRegs (s := {s with regs := Register.RC.set (Register.RC.get t.regs) s.regs})
    same (cycleExecReady_rc s _ phase)

end IsaWitness.Std.UserView
end
