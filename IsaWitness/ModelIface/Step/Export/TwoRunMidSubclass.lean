/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleMid

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable [IsaWitness.ModelIface.Step.StepFacts]

private def subclass (s : State) := Register.SPESampleSubclass.get s.regs
source_projection_frame pmuSubclass : fun (e : BitVec 16) => PMUEvent e using subclass

private theorem midState_ready {s : State} (ready : StepReady s) (w : BitVec 32) (c : BitVec 4) :
    StepReady (midState w s c) := by
  let r := condSet c (midRest w s.regs)
  have patch : (W bookkeepingReg r s).regs = r := by
    simp [W, bookkeepingReg, r, condSet, midRest, Register.__ExclusiveMonitorSet,
      Register.__BranchTaken, Register.__currentCond, Register.__ThisInstr, Register.__ThisInstrEnc,
      Regs.ref_Bool, Regs.ref_BitVec_4, Regs.ref_BitVec_32, LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  exact stepReady_of_same ⟨patch.symm, rfl, rfl, rfl⟩ (stepReady_bookkeeping s r ready)

/-- With profiling off, the specification PMU event and the inactive
SPE hook preserve the subclass field through the actual userMid. -/
theorem userMid_subclass {s t : State} {w : BitVec 32} (ready : StepReady s)
    (mid : userMid .__A64 w s = .ok () t) :
    Register.SPESampleSubclass.get t.regs = Register.SPESampleSubclass.get s.regs := by
  obtain ⟨u,pmu,live⟩ := pmu_ready s ready PMU_EVENT_INST_SPEC
  have kept := success_projection subclass _ (pmuSubclass PMU_EVENT_INST_SPEC) s u () pmu
  rw [userMid_run' w s ready.cycle.emulatorOff] at mid
  simp only [EStateM.bind,pmu] at mid
  let v := midState w u (midCond u)
  change SPEPreExecution () v = .ok () t at mid
  have off := (midState_ready live w (midCond u)).off
  obtain ⟨_,quiet,regs,_⟩ := off.speOff v ⟨rfl,rfl,rfl,rfl⟩
  simp only [SPEPreExecution,bind,EStateM.bind,quiet,Bool.false_eq_true,ite_false,pure,
    EStateM.pure] at mid
  cases mid
  rw [regs]
  exact kept

end IsaWitness.ModelIface.Step.TwoRun
end
