/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.RetWriteKeep

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! `StepReady` survives the bookkeeping and link writes of the direct branches (card-kit lane L2,
Doug D1999): the `SEE` index, `BTypeNext`, `Branchtypetaken` and the general registers (`BL`'s
`X30`). The readiness queries (`EDSCR_read`, `EDECCR_read`, `StatisticalProfilingEnabled`,
`BranchRecordAllowed`) do not read these fields (`#prop_gen` keep lemmas, as in `RetWriteKeep`);
`BttNotReset` needs the new `Branchtypetaken` to differ from `RESET`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.FootprintFrame
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
set_option Elab.async false
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView.BranchWriteKeep

/-- The fields a direct branch writes before its profiling: `BTypeNext`, `Branchtypetaken`,
`SEE` and the general registers. -/
def branchWriteReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with
    gpr := replacement.gpr
    BTypeNext := replacement.BTypeNext
    Branchtypetaken := replacement.Branchtypetaken
    bank_Int := original.bank_Int |>.set .SEE (replacement.bank_Int .SEE) }

set_option linter.unusedSectionVars false in
write_keep BranchKeep : branchWriteReg

#prop_gen ArmFull.Functions.EDSCR_read BranchKeep
  IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto by
  write_keep_inst_tac BranchKeep IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto
#prop_gen ArmFull.Functions.EDECCR_read BranchKeep
  IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto by
  write_keep_inst_tac BranchKeep IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled BranchKeep
  IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto by
  write_keep_inst_tac BranchKeep IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed BranchKeep
  IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto by
  write_keep_inst_tac BranchKeep IsaWitness.Std.UserView.BranchWriteKeep.BranchAuto

/-- Writing the branch fields of `r` keeps `StepReady`, if `r`'s branch type is not `RESET`. -/
theorem stepReady_branchWrite (s : State) (r : Regs) (h : StepReady s) (hb : BttNotReset r) :
    StepReady (W branchWriteReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, hb⟩
  · exact CycleAddress.answers_write ((BranchKeep.iff _).1
      (BranchAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write ((BranchKeep.iff _).1
      (BranchAuto.ArmFull.Functions.EDECCR_read _)) s r h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((BranchKeep.iff _).1
      (BranchAuto.ArmFull.Functions.StatisticalProfilingEnabled _)) s r h.off.speOff
  · exact CycleAddress.answers_write ((BranchKeep.iff _).1
      (BranchAuto.ArmFull.Functions.BranchRecordAllowed _)) s r h.off.brbeOff

/-- The direct-branch bookkeeping after the `SEE` set: `SEE := see`, then `Branchtypetaken :=
kind` (`B`, `B.cond`, `CBZ`: `DIR`). -/
def dirBook (see : Int) (kind : BranchType) (r : Regs) : Regs :=
  Register.Branchtypetaken.set kind (Register.SEE.set see r)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem dirBook_eq (see : Int) (kind : BranchType) (s : State) :
    ({ s with regs := dirBook see kind s.regs } : State) =
      W branchWriteReg (dirBook see kind s.regs) s := by
  simp only [W, branchWriteReg, dirBook, Register.Branchtypetaken, Register.SEE, Regs.ref_Int]
  congr 2

/-- A direct branch's type write keeps `StepReady` (any type but `RESET`). -/
theorem stepReady_dir (s : State) (see : Int) (kind : BranchType)
    (hk : kind ≠ .BranchType_RESET) (h : StepReady s) :
    StepReady { s with regs := dirBook see kind s.regs } := by
  rw [dirBook_eq]
  refine stepReady_branchWrite s _ h ?_
  simpa [BttNotReset, dirBook, Register.Branchtypetaken] using hk

/-- `BL`'s link and type writes after the `SEE` set: `SEE := see`, `X30 := v`, then
`Branchtypetaken := DIRCALL`. -/
def linkBook (see : Int) (v : BitVec 64) (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_DIRCALL (Register.R30.set v (Register.SEE.set see r))

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem linkBook_eq (see : Int) (v : BitVec 64) (s : State) :
    ({ s with regs := linkBook see v s.regs } : State) =
      W branchWriteReg (linkBook see v s.regs) s := by
  simp only [W, branchWriteReg, linkBook, Register.Branchtypetaken, Register.SEE, Register.R30,
    Regs.ref_Int, Regs.ref_gpr]
  congr 2

/-- `BL`'s link and type writes keep `StepReady`. -/
theorem stepReady_link (s : State) (see : Int) (v : BitVec 64) (h : StepReady s) :
    StepReady { s with regs := linkBook see v s.regs } := by
  rw [linkBook_eq]
  exact stepReady_branchWrite s _ h (by simp [BttNotReset, linkBook, Register.Branchtypetaken])

end IsaWitness.Std.UserView.BranchWriteKeep
