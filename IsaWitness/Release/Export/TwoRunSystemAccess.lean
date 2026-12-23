/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Dit.Run
import IsaWitness.ModelIface.Core.Export.RealCarrier
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.Release.MissingSysStep
import IsaWitness.Base.Tools.HostRegime

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.ModelIface.Model
open IsaWitness.Forms.System.Missing11
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemAccess
/-- System access outside an active transaction leaves the full state unchanged. -/
theorem sysAccess_idle (s : State)
    (h : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) :
    AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir s = .ok () s := by
  simp only [AArch64_CheckSystemAccess, HaveTME, Bind.bind, EStateM.bind,
    ModelFacts.Model.EndOfDecode.Facts.feature_run, pure]
  have ht : ArmFull.readReg Register.TSTATE s = .ok s.regs.TSTATE s := rfl
  rcases h with h|h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
  · cases hf : featureAt s.regs .FEAT_TME <;>
      simp only [ht, h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]

/-- The access check does not consume the operand. The second call supplies the final state. -/
theorem sysSeq_success (s v : State) (b : Bool) (c d : Call Unit)
    (hb : btiFault s = false) (hc : c.run s = .ok () s) (hd : d.run s = .ok () v) :
    (EodCases.eodW b (Decode.MissingSys.sysSeq c d)).run s = .ok () v := by
  have h : (Decode.MissingSys.sysSeq c d).run s = .ok () v := by
    simp only [Decode.MissingSys.sysSeq, _root_.IsaWitness.Std.Prog.run_call, hc, hd,
        _root_.IsaWitness.Std.Prog.run_done]
  cases b
  · exact h
  · simp only [EodCases.eodW, ↓reduceIte, _root_.IsaWitness.Std.Prog.run_test, hb,
      Bool.false_eq_true, h]

/-- MRS DIT, including the zero register, the decoder latch and both choice sites. -/
theorem mrs_dit_step {real : Type} [SailReal real] (t : BitVec 5) (pc : Int) (s : State)
    (hu : UserReady Mrs.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set Mrs.form.seeIndex s.regs }
    (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 5, t⟩) : SailM Unit) s =
      .ok () { skipState [2895, 2896] v with
        regs := Forms.AddSubShift.writeX64 t (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) v.regs } := by
  let v := { s with regs := Register.SEE.set Mrs.form.seeIndex s.regs }
  letI : Step.StepFacts := SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_mrs (real := real) 1 3 4 2 5 t pc s _
    hu rfl (Mrs.extra_ok.encode_mask ⟨1,3,4,2,5,t⟩)) ?_
  have hc := sysAccess_idle v hi 3 3 4 2 5 t 1
  have hr := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Dit.Run.read t v hu.el0
  have hv : btiFault v = false := hb
  change (EodCases.eodW _ _).run v = _
  exact sysSeq_success v _ _ _ _ hv hc hr

/-- Both DIT values and either BTI feature setting admit the user preconditions. -/
theorem mrs_dit_witness (d : BitVec 1) (bt : Bool) : ∃ s : State, UserReady Mrs.form s ∧
    s.regs.PSTATE.DIT = d ∧ featureAt s.regs .FEAT_BTI = bt ∧
    btiFault s = false ∧ (s.regs.TSTATE.depth >b 0) = false := by
  let s := BtiStep.readyState bt
  have r : UserReady Mrs.form s :=
    Forms.TwoRun.ReadyState.readyState_ready Mrs.form (by decide) rfl bt
  refine ⟨{ s with regs := { s.regs with PSTATE := { s.regs.PSTATE with DIT := d } } },
    ?_, rfl, Forms.TwoRun.ReadyState.readyState_bti bt, ?_, ?_⟩
  · exact ⟨r.el0, r.aarch64, r.aa64el0, r.seeLt, r.seeGe, r.noAArch32Above,
      r.implementationParameters, r.securityEncoding,
      ⟨r.census.debugResources, r.census.pmuCounters, r.census.paMax, r.census.zeroBlock,
       r.census.brbeRecords, r.census.rmeDependencies, ⟨r.census.encoding.res0Walk,
       (r.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), r.census.encoding.gptConfig, r.census.encoding.realmEL2⟩⟩⟩
  · rfl
  · rfl

theorem idle_example : ∃ s : State,
    featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false := by
  obtain ⟨s, _, _, _, _, h⟩ := mrs_dit_witness 1 true
  exact ⟨s, Or.inr h⟩

theorem seq_example : ∃ (s v : State) (_ : Bool) (c d : Call Unit),
    btiFault s = false ∧ c.run s = .ok () s ∧ d.run s = .ok () v := by
  letI : Step.StepFacts := SveV1.stepSupplier
  obtain ⟨s, hu, _, _, hb, hd⟩ := mrs_dit_witness 1 true
  exact ⟨s, _, true, .sys (.accessCheck 3 3 4 2 5 7 1), .sys (.read 3 3 4 2 5 7),
    hb, sysAccess_idle s (.inr hd) 3 3 4 2 5 7 1, IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Dit.Run.read 7 s hu.el0⟩

theorem read_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : BitVec 5) (_ : Int) (s : State), UserReady Mrs.form s ∧ btiFault s = false ∧
      (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, _, _, hb, hd⟩ := mrs_dit_witness 1 true
  exact ⟨R, inst, 7, 0, s, hu, hb, .inr hd⟩

end IsaWitness.Release.Export.TwoRunSystemAccess
