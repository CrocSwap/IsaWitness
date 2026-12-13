/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field

import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def branchPhaseWrites : List Loc :=
  [.field ._PC, .field .__BranchTaken, .field .Branchtypetaken, .bBool .__last_branch_valid,
   .field .BTypeNext, .field .SP_EL0]

private theorem decoderReadAgreement (l : Loc)
    (allowed : l = .bInt .SEE ∨ (∃ d, l = .gpr d) ∨ l ∈ branchPhaseWrites) (r before : Regs) :
    Agree branchReads before (l.copy r before) := by
  intro read member
  have disjoint : LocAlg.overlap read l = false := by
    have checked : (∀ d : Fin 31, branchReads.all (fun k => !LocAlg.overlap k (.gpr d)) = true) ∧
        branchReads.all (fun k => !LocAlg.overlap k (.bInt .SEE)) = true := by decide +kernel
    have disjoint : !LocAlg.overlap read l = true := by
      rcases allowed with rfl | ⟨d, rfl⟩ | branch
      · exact List.all_eq_true.mp checked.2 _ member
      · exact List.all_eq_true.mp (checked.1 d) _ member
      · have allBranches : branchReads.all (fun r => branchPhaseWrites.all
                                            (fun w => !LocAlg.overlap r w)) = true :=
          by decide +kernel
        exact List.all_eq_true.mp (List.all_eq_true.mp allBranches read member) l branch
    cases h : LocAlg.overlap read l <;> simp_all
  rw [LocAlg.copy_comm _ _ disjoint, LocAlg.copy_self]

theorem cycleExecReady_decoderData (s : State) (r : Regs) (l : Loc)
    (allowed : l = .bInt .SEE ∨ (∃ d, l = .gpr d) ∨ l ∈ branchPhaseWrites)
        (phase : CycleExecReady s)
    (nonReset : BttNotReset (l.copy r s.regs)) :
    CycleExecReady {s with regs := l.copy r s.regs} := by
  let t := {s with regs := l.copy r s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree := decoderReadAgreement l allowed r s.regs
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
  simp only [branchPhaseWrites, List.mem_cons, List.mem_nil_iff, or_false] at allowed
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
      rcases allowed with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := by
      rcases allowed with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  rcases allowed with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, nonReset⟩, security⟩

/-- The decoder SEE write keeps the execution-phase controls. -/
theorem cycleExecReady_see (s : State) (see : Int) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.SEE.set see s.regs} :=
  cycleExecReady_decoderData s (Register.SEE.set see s.regs) (.bInt .SEE) (Or.inl rfl) phase
    ((cycleExecReady_iff s).1 phase).1.btt

/-- The architectural X-register write keeps the execution-phase controls. -/
theorem cycleExecReady_writeX64 (s : State) (phase : CycleExecReady s) (d : BitVec 5)
    (v : BitVec 64) :
    CycleExecReady {s with regs := writeX64 d v s.regs} := by
  by_cases zero : d.toNat = 31
  · simpa only [writeX64, zero, ite_true] using phase
  · have index : d.toNat < 31 := by have := d.isLt; omega
    let l : Loc := .gpr ⟨d.toNat, index⟩
    have update : l.copy (writeX64 d v s.regs) s.regs = writeX64 d v s.regs := by
      simp [l, writeX64, zero, Loc.copy, Vector.setIfInBounds, Array.setIfInBounds, index]
    have kept := cycleExecReady_decoderData s (writeX64 d v s.regs) l (Or.inr (Or.inl ⟨_, rfl⟩))
        phase
      ((cycleExecReady_iff s).1 phase).1.btt
    rw [update] at kept
    exact kept

private theorem cycleExecReady_scalarRestore (fp : Footprint) (s : State) (values : Regs)
    (phase : CycleExecReady s) (safeLoc : ∀ loc ∈ fp, loc = .bInt .SEE ∨ ∃ d, loc = .gpr d) :
    CycleExecReady {s with regs := fp.restore values s.regs} := by
  induction fp generalizing s with
  | nil => exact phase
  | cons loc rest restReady =>
    have safe := safeLoc loc (List.Mem.head _)
    have allowed : loc = .bInt .SEE ∨ (∃ d, loc = .gpr d) ∨ loc ∈ branchPhaseWrites :=
      safe.elim Or.inl (fun gpr => Or.inr (Or.inl gpr))
    have btt : BttNotReset (loc.copy values s.regs) := by
      rcases safe with rfl | ⟨_, rfl⟩ <;> exact ((cycleExecReady_iff s).1 phase).1.btt
    have after := cycleExecReady_decoderData s values loc allowed phase btt
    exact restReady {s with regs := loc.copy values s.regs} after
      (fun l member => safeLoc l (List.Mem.tail loc member))

/-- An ordinary body can reuse its checked register footprint to preserve cycle
execution readiness when it writes only SEE or general-purpose registers. -/
theorem cycleExecReady_scalarFrames (fp : Footprint) (s : State) (update : Regs → Regs)
    (phase : CycleExecReady s) (safeLoc : ∀ loc ∈ fp, loc = .bInt .SEE ∨ ∃ d, loc = .gpr d)
    (distinct : fp.Pairwise (fun l l' => LocAlg.overlap l l' = false)) (frame : fp.Frames update) :
    CycleExecReady {s with regs := update s.regs} := by
  have applied : fp.restore (update s.regs) s.regs = update s.regs := by
    calc
      _ = fp.restore (update s.regs) (fp.restore s.regs (update s.regs)) :=
        congrArg (fp.restore (update s.regs)) (frame s.regs).symm
      _ = _ := by rw [Exception.restore_restore _ distinct, Exception.restore_self]
  have preserved := cycleExecReady_scalarRestore fp s (update s.regs) phase safeLoc
  rwa [applied] at preserved


theorem cycleExecReady_branchRegister (s : State) (bt : BranchType)
    (phase : CycleExecReady s) (nonReset : bt ≠ .BranchType_RESET) :
    CycleExecReady {s with regs := Register.Branchtypetaken.set bt s.regs} :=
  cycleExecReady_decoderData s (Register.Branchtypetaken.set bt s.regs) (.field .Branchtypetaken)
    (Or.inr (Or.inr (by decide))) phase nonReset

theorem cycleExecReady_branchPC (s : State) (address : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register._PC.set address s.regs} :=
  cycleExecReady_decoderData s (Register._PC.set address s.regs) (.field ._PC)
      (Or.inr (Or.inr (by decide)))
    phase ((cycleExecReady_iff s).1 phase).1.btt

theorem cycleExecReady_branchTaken (s : State) (taken : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.__BranchTaken.set taken s.regs} :=
  cycleExecReady_decoderData s (Register.__BranchTaken.set taken s.regs) (.field .__BranchTaken)
      (Or.inr (Or.inr (by decide)))
    phase ((cycleExecReady_iff s).1 phase).1.btt

theorem cycleExecReady_lastBranchValid (s : State) (valid : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.__last_branch_valid.set valid s.regs} :=
  cycleExecReady_decoderData s (Register.__last_branch_valid.set valid s.regs)
      (.bBool .__last_branch_valid)
    (Or.inr (Or.inr (by decide))) phase ((cycleExecReady_iff s).1 phase).1.btt

theorem cycleExecReady_branchTypeNext (s : State) (bits : BitVec 2) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.BTypeNext.set bits s.regs} :=
  cycleExecReady_decoderData s (Register.BTypeNext.set bits s.regs) (.field .BTypeNext)
    (Or.inr (Or.inr (by decide))) phase ((cycleExecReady_iff s).1 phase).1.btt

theorem cycleExecReady_writeR30 (s : State) (value : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.R30.set value s.regs} := by
  have target : Register.R30.set value s.regs = writeX64 30#5 value s.regs := by
    simp [writeX64, Register.R30, Regs.ref_gpr, Vector.setIfInBounds, Array.setIfInBounds]
  rw [target]
  exact cycleExecReady_writeX64 s phase 30#5 value

/-- A scalar destination write to the user stack pointer keeps instruction readiness. -/
theorem cycleExecReady_writeSP_EL0 (s : State) (value : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.SP_EL0.set value s.regs} :=
  cycleExecReady_decoderData s (Register.SP_EL0.set value s.regs) (.field .SP_EL0)
    (Or.inr (Or.inr (by decide))) phase ((cycleExecReady_iff s).1 phase).1.btt

end IsaWitness.Std.UserView
end
