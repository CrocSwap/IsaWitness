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

private def subclass (s : State) :=
  (Register.SPESampleSubclass.get s.regs, Register.SPESampleEvents.get s.regs)

source_projection_frame pmuCounter : fun (ev : BitVec 16) (i : Int) =>
  PMUEvent__2 ev 1 i using subclass
source_projection_frame incCounter : IncrementInstructionCounter 1 using subclass
source_projection_frame numCounters : GetNumEventCounters () using subclass
source_projection_frame have64 : HaveAArch64 () using subclass
source_projection_frame haveIcnt : HavePMUv3ICNTR () using subclass

private theorem idleBind (s : State) (k : Bool → SailM Unit)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (frame : Preserves subclass (k false)) {t : State}
    (result : (readReg Register.SPESampleInFlight >>= k) s = .ok () t) :
    subclass t = subclass s := by
  have read : (readReg Register.SPESampleInFlight : SailM Bool) s = .ok false s := by
    change EStateM.Result.ok (Register.SPESampleInFlight.get s.regs) s = _
    rw [idle]
  simp only [bind,EStateM.bind,read] at result
  exact success_projection subclass _ frame _ _ _ result

private theorem pmuIdle {s t : State} (ev : BitVec 16)
    (idle : Register.SPESampleInFlight.get s.regs = false) (pmu : PMUEvent ev s = .ok () t) :
    subclass t = subclass s := by
  unfold PMUEvent PMUEvent__1 at pmu
  refine idleBind s _ idle ?_ pmu
  simp only [Bool.false_eq_true,ite_false]
  repeat' first
    | exact pmuCounter _ _
    | exact incCounter
    | exact numCounters
    | exact have64
    | exact haveIcnt
    | apply pure_preserves
    | (refine bind_preserves subclass (PMUEvent__2 ev 1 _) _ (pmuCounter ev _) ?_; intro; apply pure_preserves)
    | apply bind_preserves
    | apply ite_preserves
    | apply IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves
    | rfl
    | (intro)

variable [IsaWitness.ModelIface.Step.StepFacts]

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
SPE hook preserve subclass and event fields through the actual userMid. -/
theorem userMid_fields {s t : State} {w : BitVec 32} (ready : StepReady s)
    (mid : userMid .__A64 w s = .ok () t) :
    Register.SPESampleSubclass.get t.regs = Register.SPESampleSubclass.get s.regs ∧
    Register.SPESampleEvents.get t.regs = Register.SPESampleEvents.get s.regs ∧
    Register.__BranchTaken.get t.regs = false ∧ Register.__ThisInstr.get t.regs = w := by
  obtain ⟨u,pmu,live⟩ := pmu_ready s ready PMU_EVENT_INST_SPEC
  have kept := pmuIdle _ ready.off.speIdle pmu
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
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept,rfl,rfl⟩

theorem userMid_subclass {s t : State} {w : BitVec 32} (ready : StepReady s)
    (mid : userMid .__A64 w s = .ok () t) :
    Register.SPESampleSubclass.get t.regs = Register.SPESampleSubclass.get s.regs ∧
    Register.SPESampleEvents.get t.regs = Register.SPESampleEvents.get s.regs := by
  obtain ⟨subclass,events,_⟩ := userMid_fields ready mid
  exact ⟨subclass,events⟩

end IsaWitness.ModelIface.Step.TwoRun
end
