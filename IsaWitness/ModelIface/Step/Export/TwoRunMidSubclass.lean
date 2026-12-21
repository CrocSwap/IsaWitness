/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.CycleExecuteFrames.Bookkeeping
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Step.TwoRun.CycleMid
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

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

/-- Retirement preserves the inactive SPE scratch fields and the debug
pipe register. All three lie inside the coarse cycle footprint. -/
theorem retireFields [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {z u t : State} (ready : CycleExecReady z)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED z = .ok () u) (done : userEnd u = .ok () t) :
    Register.SPESampleSubclass.get t.regs = Register.SPESampleSubclass.get z.regs ∧
    Register.SPESampleEvents.get t.regs = Register.SPESampleEvents.get z.regs ∧
    Register._EDSCR.get t.regs = Register._EDSCR.get z.regs := by
  obtain ⟨step,ns⟩ := ready
  have kept := pmuIdle _ step.off.speIdle pmu
  obtain ⟨_,run,live⟩ := pmu_ready z step PMU_EVENT_INST_RETIRED
  rw [pmu] at run
  cases run
  obtain ⟨_,run,_,_,_,_,regs⟩ :=
    Debug.Off.pmu_quiet z step.off step.user PMU_EVENT_INST_RETIRED
  rw [pmu] at run
  cases run
  have feat : u.regs.FeatureImpl = z.regs.FeatureImpl := by
    have := congrArg Regs.FeatureImpl regs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have scr : Register.SCR_EL3.get u.regs = Register.SCR_EL3.get z.regs := by
    have := congrFun (congrArg Regs.bank_BitVec_64 regs) .SCR_EL3
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have ns' : NonSecureCycle u.regs := by
    unfold NonSecureCycle Regime.haveEL at ns ⊢
    rw [scr]
    simp only [featureAt, feat] at ns ⊢
    exact ns
  have last := hUE.userEnd_agree u t live.off.speIdle (fun _ =>
    ⟨ns'.1,ns'.2.1,ns'.2.2,live.user.noAArch32Above,live.user.aa64el0,
      by rw [live.user.el0]; exact fun h => absurd h (by decide),live.off.mdscr.1⟩) done
  refine ⟨Eq.trans ?_ (congrArg Prod.fst kept), Eq.trans ?_ (congrArg Prod.snd kept),
    Eq.trans ?_ (hSE.pmu_edscr _ _ _ _ pmu)⟩
  · have h := last (.bBitVec_8 .SPESampleSubclass) (by decide +kernel)
    simpa [Loc.copy, subclass] using (congrArg Register.SPESampleSubclass.get (h _ (.head _))).symm
  · have h := last (.bBitVec_64 .SPESampleEvents) (by decide +kernel)
    simpa [Loc.copy, subclass] using (congrArg Register.SPESampleEvents.get (h _ (.head _))).symm
  · have h := last (.bBitVec_32 ._EDSCR) (by decide +kernel)
    simpa [Loc.copy] using (congrArg Register._EDSCR.get (h _ (.head _))).symm

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Applying the pipe update twice with an unchanged external channel
has the same effect as applying it once. -/
theorem pipeStable {r q : Regs}
    (ed : Register._EDSCR.get q = _update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1)
    (md : Register.MDCCSR_EL0.get q = Register.MDCCSR_EL0.get r) :
    _update_EDSCR_Type_PipeAdv (Exception.edscrB q) 1#1 =
      _update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1 := by
  unfold Exception.edscrB
  rw [ed, md]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Exception.edscrB, _update_EDSCR_Type_PipeAdv, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.getLsbD_and, BitVec.getLsbD_or]
  have idem : ∀ x y a b v : Bool,
      (x && (y && (x && (y && v || a) || b) || a) || b) = (x && (y && v || a) || b) :=
    by decide
  exact idem _ _ _ _ _

end IsaWitness.ModelIface.Step.TwoRun
end
