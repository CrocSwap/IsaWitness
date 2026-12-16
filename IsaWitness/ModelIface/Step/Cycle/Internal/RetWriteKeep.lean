/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! `StepReady` survives the branch bookkeeping writes of `ret`: `BTypeNext`, `Branchtypetaken` and
the `SEE` index (boss 08:55Z, for the RET card arm). The readiness queries (`EDSCR_read`,
`EDECCR_read`, `StatisticalProfilingEnabled`, `BranchRecordAllowed`) do not read these fields
(`#prop_gen` keep lemmas, as for `stepReady_bookkeeping`); `BttNotReset` needs the new
`Branchtypetaken` to differ from `RESET`, which `RET` does. -/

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

namespace IsaWitness.Std.UserView.RetWriteKeep

/-- The branch bookkeeping fields `ret` writes: `BTypeNext`, `Branchtypetaken`, `SEE`. -/
def retWriteReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with
    BTypeNext := replacement.BTypeNext
    Branchtypetaken := replacement.Branchtypetaken
    bank_Int := original.bank_Int |>.set .SEE (replacement.bank_Int .SEE) }

write_keep RetKeep : retWriteReg

#prop_gen ArmFull.Functions.EDSCR_read RetKeep IsaWitness.Std.UserView.RetWriteKeep.RetAuto
  by
  write_keep_inst_tac RetKeep IsaWitness.Std.UserView.RetWriteKeep.RetAuto
#prop_gen ArmFull.Functions.EDECCR_read RetKeep
  IsaWitness.Std.UserView.RetWriteKeep.RetAuto by
  write_keep_inst_tac RetKeep IsaWitness.Std.UserView.RetWriteKeep.RetAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled RetKeep
  IsaWitness.Std.UserView.RetWriteKeep.RetAuto by
  write_keep_inst_tac RetKeep IsaWitness.Std.UserView.RetWriteKeep.RetAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed RetKeep
  IsaWitness.Std.UserView.RetWriteKeep.RetAuto by
  write_keep_inst_tac RetKeep IsaWitness.Std.UserView.RetWriteKeep.RetAuto

/-- Writing the `ret` bookkeeping fields of `r` keeps `StepReady`, if `r`'s branch type is not
`RESET`. -/
theorem stepReady_retWrite (s : State) (r : Regs) (h : StepReady s) (hb : BttNotReset r) :
    StepReady (W retWriteReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, hb⟩
  · exact CycleAddress.answers_write ((RetKeep.iff _).1
      (RetAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write ((RetKeep.iff _).1
      (RetAuto.ArmFull.Functions.EDECCR_read _)) s r h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((RetKeep.iff _).1
      (RetAuto.ArmFull.Functions.StatisticalProfilingEnabled _)) s r h.off.speOff
  · exact CycleAddress.answers_write ((RetKeep.iff _).1
      (RetAuto.ArmFull.Functions.BranchRecordAllowed _)) s r h.off.brbeOff

/-- The `ret` bookkeeping after the `SEE` set: `SEE := see`, `BTypeNext := 0`,
`Branchtypetaken := RET` (`Release.Export.SvebRet.retRegs (Register.SEE.set see r)` unfolds to
`retBook see r`). -/
def retBook (see : Int) (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_RET (Register.BTypeNext.set 0#2 (Register.SEE.set see r))

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem retBook_eq (see : Int) (s : State) :
    ({ s with regs := retBook see s.regs } : State) = W retWriteReg (retBook see s.regs) s := by
  simp only [W, retWriteReg, retBook, Register.Branchtypetaken, Register.BTypeNext, Register.SEE,
    Regs.ref_Int]
  congr 2

/-- `ret`'s bookkeeping writes keep `StepReady`. -/
theorem stepReady_ret (s : State) (see : Int) (h : StepReady s) :
    StepReady { s with regs := retBook see s.regs } := by
  rw [retBook_eq]
  exact stepReady_retWrite s _ h (by simp [BttNotReset, retBook, Register.Branchtypetaken])

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Setting `SEE` to its own value changes nothing. -/
theorem see_set_get (r : Regs) : Register.SEE.set (Register.SEE.get r) r = r := by
  have e : RegMap.set r.bank_Int .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext k; simp only [RegMap.set]; split <;> simp_all
  simp only [Register.SEE, Regs.ref_Int, e]

/-- `BTypeNext := 0`, `Branchtypetaken := RET` alone (`SvebM1b.retRegs`) keep `StepReady`. -/
theorem stepReady_retRegs (s : State) (h : StepReady s) :
    StepReady { s with regs := (Register.Branchtypetaken.set .BranchType_RET
      (Register.BTypeNext.set 0#2 s.regs)) } := by
  have k := stepReady_ret s (Register.SEE.get s.regs) h
  simp only [retBook, see_set_get] at k
  exact k

end IsaWitness.Std.UserView.RetWriteKeep
