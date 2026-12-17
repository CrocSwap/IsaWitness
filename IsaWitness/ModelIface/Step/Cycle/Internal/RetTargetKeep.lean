/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! `StepReady` survives the branch target write of `ret`: `_PC` and `__BranchTaken` (tworun,
D2122 E-ret). The readiness queries (`EDSCR_read`, `EDECCR_read`, `StatisticalProfilingEnabled`,
`BranchRecordAllowed`) do not read these fields (`#prop_gen` keep lemmas, as for
`RetWriteKeep`); `BttNotReset` reads `Branchtypetaken`, which the write leaves alone. -/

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

namespace IsaWitness.Std.UserView.RetTargetKeep

/-- The branch target fields `ret` writes: `_PC`, `__BranchTaken`. -/
def retTargetReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with
    _PC := replacement._PC
    __BranchTaken := replacement.__BranchTaken }

write_keep TgtKeep : retTargetReg

#prop_gen ArmFull.Functions.EDSCR_read TgtKeep IsaWitness.Std.UserView.RetTargetKeep.TgtAuto
  by
  write_keep_inst_tac TgtKeep IsaWitness.Std.UserView.RetTargetKeep.TgtAuto
#prop_gen ArmFull.Functions.EDECCR_read TgtKeep
  IsaWitness.Std.UserView.RetTargetKeep.TgtAuto by
  write_keep_inst_tac TgtKeep IsaWitness.Std.UserView.RetTargetKeep.TgtAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled TgtKeep
  IsaWitness.Std.UserView.RetTargetKeep.TgtAuto by
  write_keep_inst_tac TgtKeep IsaWitness.Std.UserView.RetTargetKeep.TgtAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed TgtKeep
  IsaWitness.Std.UserView.RetTargetKeep.TgtAuto by
  write_keep_inst_tac TgtKeep IsaWitness.Std.UserView.RetTargetKeep.TgtAuto

/-- Writing the `ret` target fields of `r` keeps `StepReady`. -/
theorem stepReady_targetWrite (s : State) (r : Regs) (h : StepReady s) :
    StepReady (W retTargetReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact CycleAddress.answers_write ((TgtKeep.iff _).1
      (TgtAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write ((TgtKeep.iff _).1
      (TgtAuto.ArmFull.Functions.EDECCR_read _)) s r h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((TgtKeep.iff _).1
      (TgtAuto.ArmFull.Functions.StatisticalProfilingEnabled _)) s r h.off.speOff
  · exact CycleAddress.answers_write ((TgtKeep.iff _).1
      (TgtAuto.ArmFull.Functions.BranchRecordAllowed _)) s r h.off.brbeOff

/-- `_PC := a`, `__BranchTaken := true` keep `StepReady`. -/
theorem stepReady_pcWrite (s : State) (a : BitVec 64) (h : StepReady s) :
    StepReady { s with regs := { s.regs with _PC := a, __BranchTaken := true } } := by
  have k := stepReady_targetWrite s { s.regs with _PC := a, __BranchTaken := true } h
  simpa only [W, retTargetReg] using k

end IsaWitness.Std.UserView.RetTargetKeep
