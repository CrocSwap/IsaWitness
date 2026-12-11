/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Forms.ScalarDataAtEl0
import IsaWitness.Std.Forms.Branch.ConfiguredEl0Decode
import IsaWitness.Chip.GB10.L1ReadinessWitnesses
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.MoveWide.Movz
import all IsaWitness.Std.Forms.MoveWide.Movk
import all IsaWitness.Std.Forms.LogicalShift.Eor
import all IsaWitness.Std.Forms.AddSubShift.Add

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Forms

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private theorem hitsScalarDataDecodeGuards :
    let s := vheWitness (-1)
    MatchesChipFull gb10 s.regs ∧ s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧
      Register.SEE.get s.regs < MoveWide.Movz.form.seeIndex ∧
      Register.SEE.get s.regs < MoveWide.Movk.form.seeIndex ∧
      Register.SEE.get s.regs < LogicalShift.Eor.form.seeIndex ∧
      Register.SEE.get s.regs < AddSubShift.Add.form.seeIndex := by
  exact ⟨(vheWitnessMatches (-1)).full, gb10_execution_config.el0, gb10_execution_config.aarch64,
    gb10_execution_config.aa64el0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem rejectsHighSeeOnTheSameChip :
    let s := vheWitness 20000
    MatchesChipFull gb10 s.regs ∧ ¬ Register.SEE.get s.regs < MoveWide.Movz.form.seeIndex ∧
      ¬ Register.SEE.get s.regs < MoveWide.Movk.form.seeIndex ∧
      ¬ Register.SEE.get s.regs < LogicalShift.Eor.form.seeIndex ∧
      ¬ Register.SEE.get s.regs < AddSubShift.Add.form.seeIndex := by
  exact ⟨(vheWitnessMatches 20000).full,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem hitsBranchDecodeGuards :
    let s := vheWitness (-1)
    MatchesChipFull gb10 s.regs ∧ ReadyBtiStep.ExecutionConfig s.regs ∧
      Register.SEE.get s.regs < Branch.RET.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.B.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.BL.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.BCond.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.CBZ.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.CBNZ.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.TBZ.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.TBNZ.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.BR.form.seeIndex ∧
      Register.SEE.get s.regs < Branch.BLR.form.seeIndex := by
  exact ⟨(vheWitnessMatches (-1)).full, gb10_execution_config,
    by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

