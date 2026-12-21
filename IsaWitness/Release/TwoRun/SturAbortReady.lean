/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturScope
import IsaWitness.ModelIface.Step.Export.DebugOffRegs
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.Stur
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

namespace Single


open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.S3DcVa
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

private def seed := seen form (source 4096)

private theorem usr : Debug.UserCtx seed :=
  ⟨rfl,rfl,user.noAArch32Above,user.securityEncoding,user.aa64el0,user.pmuCounters⟩

private theorem cfgSeed : KernelMaintainedCfg seed.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds seed.regs = true := by decide +kernel
  exact ⟨atoms, software.edscrNonDebug, mair, software.4⟩

private theorem quiet : Debug.Off seed := by
  refine ⟨off.mdscr, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, off.noHalt.edecr⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs usr secure cfgSeed, rfl, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs usr secure cfgSeed⟩
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1

theorem abortReady : CycleExecReady (initial 4096) ∧ ExecFrame (initial 4096).regs := by
  have h : (initial 4096).regs = seed.regs := regs _
  refine ⟨⟨⟨IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs h quiet, ?_, ?_, ?_⟩,
    ?_⟩, ?_⟩
  · constructor <;> rw [h]
    · exact usr.el0
    · exact usr.aarch64
    · exact usr.noAArch32Above
    · exact usr.securityEncoding
    · exact usr.aa64el0
    · exact usr.pmuCounters
  · rw [h]
    exact ⟨entry.1.1.cycle.emulatorOff, entry.1.1.cycle.edesrZero⟩
  · rw [h]
    exact entry.1.1.btt
  · rw [h]
    exact secure
  · rw [h]
    exact ⟨entry.2.1.1, rfl⟩

end Single
end
end IsaWitness.Release.TwoRun.Store
