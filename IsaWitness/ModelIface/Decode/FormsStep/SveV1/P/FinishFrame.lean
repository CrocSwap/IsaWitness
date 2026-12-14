/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Finish
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Finish
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Decode.FormsStep
variable [hExec : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]

private def Apart (fp : Footprint) : Prop :=
  ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l ∈ fp, LocAlg.overlap k l = false

private theorem gpr_disjoint (i : Fin 31) : Apart [.gpr i] := by
  unfold Apart
  revert i
  decide +kernel

theorem gpr (s : State) (phase : CycleExecReady s) (rd : BitVec 5) (v : BitVec 64) :
    CycleExecReady {s with regs := Forms.AddSubShift.writeX64 rd v s.regs} := by
  apply hExec.cycleExecReady_frames_value _ _ (hGpr.frames rd (fun _ => v)) s _ _ phase
  · unfold GprResult.footprint
    split
    · exact gpr_disjoint _
    · simp
  · unfold Forms.AddSubShift.writeX64
    split <;> exact phase.1.btt

theorem vector (s : State) (phase : CycleExecReady s) (i : Fin 32) (v : BitVec 2048) :
    CycleExecReady {s with regs := SimdReg.updateZ i v s.regs} := by
  apply hExec.cycleExecReady_frames_value _ _ (hZ.updateZ_frames i v) s _ phase.1.btt phase
  revert i
  decide +kernel

variable [hBase : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem pred (s : State) (phase : CycleExecReady s) (i : Fin 16) (v : BitVec 256) :
    CycleExecReady {s with regs := Write.updateP i v s.regs} := by
  apply hExec.cycleExecReady_frames_value _ _ (Write.updateP_frames i v) s _ phase.1.btt phase
  revert i
  decide +kernel

theorem nzcv (s : State) (phase : CycleExecReady s) (v : BitVec 4) :
    CycleExecReady {s with regs := IntKit.setNZCV v s.regs} := by
  have fr : Footprint.Frames [.nzcv] (IntKit.setNZCV v) := by intro r; rfl
  apply hExec.cycleExecReady_frames_value _ _ fr s _ phase.1.btt phase
  decide +kernel

end IsaWitness.Std.SveV1.Finish
