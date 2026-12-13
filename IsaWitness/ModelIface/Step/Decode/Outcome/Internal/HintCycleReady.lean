/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.VectorCycleReady
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.VectorCycleReady
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Execution readiness across the control-register writes made by HINT and its PAC aliases. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength
    IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 24000


private def hintWrites : List Loc :=
  [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32 ._DormantCtlReg,
   .field .BTypeCompatible, .field .RC]

private theorem hintReadAgreement (l : Loc) (allowed : l ∈ hintWrites) (r before : Regs) :
    Agree branchReads before (l.copy r before) := by
  intro read member
  have checked : branchReads.all (fun k => hintWrites.all (fun w => !LocAlg.overlap k w)) = true :=
    by decide +kernel
  have apart := List.all_eq_true.mp (List.all_eq_true.mp checked read member) l allowed
  have disjoint : LocAlg.overlap read l = false := by cases h : LocAlg.overlap read l <;> simp_all
  rw [LocAlg.copy_comm _ _ disjoint, LocAlg.copy_self]

private theorem cycleExecReady_hintCopy (s : State) (r : Regs) (l : Loc)
    (allowed : l ∈ hintWrites) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := l.copy r s.regs} := by
  let t := {s with regs := l.copy r s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree := hintReadAgreement l allowed r s.regs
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
  simp only [hintWrites, List.mem_cons, List.mem_nil_iff, or_false] at allowed
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
      rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := by
      rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩


theorem cycleExecReady_EventRegister (s : State) (v : BitVec 1) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.EventRegister.set v s.regs} := by
  have ready := cycleExecReady_hintCopy s (Register.EventRegister.set v s.regs)
      (.bBitVec_1 .EventRegister) (by decide) phase
  simpa only [Loc.copy, Register.EventRegister, RegisterRef.set, Regs.ref_BitVec_1,
              LocAlg.regmap_set_get] using ready

theorem cycleExecReady_IsWFEsleep (s : State) (v : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.IsWFEsleep.set v s.regs} := by
  have ready := cycleExecReady_hintCopy s (Register.IsWFEsleep.set v s.regs) (.bBool .IsWFEsleep)
      (by decide) phase
  simpa only [Loc.copy, Register.IsWFEsleep, RegisterRef.set, Regs.ref_Bool,
              LocAlg.regmap_set_get] using ready

theorem cycleExecReady_IsWFIsleep (s : State) (v : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.IsWFIsleep.set v s.regs} := by
  have ready := cycleExecReady_hintCopy s (Register.IsWFIsleep.set v s.regs) (.bBool .IsWFIsleep)
      (by decide) phase
  simpa only [Loc.copy, Register.IsWFIsleep, RegisterRef.set, Regs.ref_Bool,
              LocAlg.regmap_set_get] using ready

theorem cycleExecReady_DormantCtlReg (s : State) (v : BitVec 32) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register._DormantCtlReg.set v s.regs} := by
  have ready := cycleExecReady_hintCopy s (Register._DormantCtlReg.set v s.regs)
      (.bBitVec_32 ._DormantCtlReg) (by decide) phase
  simpa only [Loc.copy, Register._DormantCtlReg, RegisterRef.set, Regs.ref_BitVec_32,
              LocAlg.regmap_set_get] using ready

theorem cycleExecReady_BTypeCompatible (s : State) (v : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.BTypeCompatible.set v s.regs} := by
  have ready := cycleExecReady_hintCopy s (Register.BTypeCompatible.set v s.regs)
      (.field .BTypeCompatible) (by decide) phase
  exact ready


theorem cycleExecReady_rcFrame {s t : State}
    (same : Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) (phase : CycleExecReady s) :
    CycleExecReady t := by
  have eq : (Loc.field .RC).copy t.regs s.regs = t.regs := by
    conv => lhs; arg 3; rw [← same]
    rfl
  have ready := cycleExecReady_hintCopy s t.regs (.field .RC) (by decide) phase
  exact cycleExecReady_sameRegs eq.symm ready

end IsaWitness.Std.UserView
end
