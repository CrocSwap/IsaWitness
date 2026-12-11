/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
public section

/-! Projection facts for live vector-register and FPSR writes. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private theorem sysRegReadAgreement (l : Loc)
    (allowed : l = .bBitVec_64 .TPIDR_EL0 ∨ l = .field .FPCR) (r before : Regs) :
    Agree branchReads before (l.copy r before) := by
  intro read member
  have disjoint : LocAlg.overlap read l = false := by
    have checked : (branchReads.all (fun k => !LocAlg.overlap k (.bBitVec_64 .TPIDR_EL0)) = true) ∧
        branchReads.all (fun k => !LocAlg.overlap k (.field .FPCR)) = true := by decide +kernel
    have disjoint : !LocAlg.overlap read l = true := by
      rcases allowed with rfl | rfl
      · exact List.all_eq_true.mp checked.1 _ member
      · exact List.all_eq_true.mp checked.2 _ member
    cases h : LocAlg.overlap read l <;> simp_all
  rw [LocAlg.copy_comm _ _ disjoint, LocAlg.copy_self]

private theorem cycleExecReady_sysRegCopy (s : State) (r : Regs) (l : Loc)
    (allowed : l = .bBitVec_64 .TPIDR_EL0 ∨ l = .field .FPCR) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := l.copy r s.regs} := by
  let t := {s with regs := l.copy r s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree := sysRegReadAgreement l allowed r s.regs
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
      rcases allowed with rfl | rfl <;> rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := by
      rcases allowed with rfl | rfl <;> rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  rcases allowed with rfl | rfl <;>
    exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩


theorem cycleExecReady_fpcr (s : State) (v : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := {s.regs with FPCR := v}} :=
  cycleExecReady_sysRegCopy s {s.regs with FPCR := v} (.field .FPCR) (Or.inr rfl) phase

theorem cycleExecReady_tpidr (s : State) (v : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.TPIDR_EL0.set v s.regs} := by
  have live := cycleExecReady_sysRegCopy s (Register.TPIDR_EL0.set v s.regs) (.bBitVec_64 .TPIDR_EL0) (Or.inl rfl) phase
  simpa only [Loc.copy, Register.TPIDR_EL0, RegisterRef.set, Regs.ref_BitVec_64, LocAlg.regmap_set_get] using live

end IsaWitness.Std.UserView
end
