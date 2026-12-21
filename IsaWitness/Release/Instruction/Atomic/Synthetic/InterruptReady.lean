/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.InterruptPoll
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Fetch
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.UserTree

public section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
attribute [local instance] stepSupplier

private theorem pendingSoftware : KernelMaintainedCfg pending.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds pending.regs = true := by decide +kernel
  exact ⟨atoms, software.edscrNonDebug, mair, software.e0pd1⟩

theorem pendingOff : Debug.Off pending := by
  have ctx : Debug.UserCtx pending :=
    ⟨rfl, rfl, user.noAArch32Above, user.securityEncoding, user.aa64el0, user.pmuCounters⟩
  refine ⟨off.mdscr, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, off.noHalt.edecr⟩,
    IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs ctx secure pendingSoftware, rfl, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs ctx secure pendingSoftware⟩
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

theorem pendingReady : UserReadyCycle pending := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := ready
  obtain ⟨k,l,m,n,o,p,q,r,t,u⟩ := g
  exact ⟨a,b,c,d,e,f,⟨k,l,m,n,o,p,q,r,t,u⟩,h,i,
    ⟨pendingSoftware,pendingOff,j.catchQuiet,⟨j.cycleReady.emulatorOff,j.cycleReady.edesrZero⟩⟩⟩

end IsaWitness.Release.Instruction.Atomic.Synthetic
