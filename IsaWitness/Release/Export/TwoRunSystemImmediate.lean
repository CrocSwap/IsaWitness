/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSystemAccess
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.ModelIface.Model
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.Export.TwoRunSystemAccess
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemImmediate

/-- Both BTI settings have a ready synthetic state implementing DIT. -/
theorem imm_ready (bt : Bool) : ∃ s : State, UserReady MsrImmediate.form s ∧
    featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_BTI = bt ∧
    btiFault s = false ∧ (s.regs.TSTATE.depth >b 0) = false := by
  refine ⟨BtiStep.readyState bt, Forms.TwoRun.ReadyState.readyState_ready MsrImmediate.form
    (by decide) rfl bt, ?_, Forms.TwoRun.ReadyState.readyState_bti bt, rfl, rfl⟩
  apply Forms.TwoRun.ReadyState.readyState_on <;> decide

theorem imm_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : BitVec 4) (_ : Int) (s : State), UserReady MsrImmediate.form s ∧ btiFault s = false ∧
      (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, _, _, hb, hd⟩ := imm_ready true
  exact ⟨R, inst, 1, 0, s, hu, hb, .inr hd⟩

theorem see_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (x : MsrImmediate.Fields) (_ : Int) (s : State) (next : String),
      UserReady MsrImmediate.form s ∧ MsrImmediate.routingError x = some next := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, _⟩ := imm_ready false
  exact ⟨R, inst, ⟨⟨0, 1, 2⟩, by decide⟩, 0, s, "AXFLAG", hu, rfl⟩

/-- Retry aliases leave the SEE index for the next decoder, before any access check. -/
theorem msr_imm_see {real : Type} [SailReal real] (x : MsrImmediate.Fields)
    (pc : Int) (s : State) (next : String) (hu : UserReady MsrImmediate.form s)
    (hr : MsrImmediate.routingError x = some next) :
    (__DecodeA64 (real := real) pc (MsrImmediate.encode x) : SailM Unit) s =
      .error (.User (.Error_See next))
        { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs } := by
  letI : Step.StepFacts := SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr_imm (real := real)
    x.val.op1 x.val.crm x.val.op2 pc s _ hu rfl (MsrImmediate.extra_ok.encode_mask x)
    x.property.1 x.property.2) ?_
  change (MsrImmediate.body _ x).run { s with regs := Register.SEE.set 703 s.regs } = _
  rw [MsrImmediate.body, hr]
  exact _root_.IsaWitness.Std.Prog.run_raise _ _

private theorem resume (c : Call Unit) (k : Unit → Prog) (v : State)
    (hc : c.run v = .ok () v) :
    (Prog.call (fun _ => c) k).run v = (k ()).run v := by
  rw [_root_.IsaWitness.Std.Prog.run_call, hc]

/-- All CRm values use bit zero. Without DIT the feature gate raises undefined after
the two selection sites. Neither path retries a different instruction. -/
theorem msr_imm_dit_step {real : Type} [SailReal real] (x : BitVec 4) (pc : Int) (s : State)
    (hu : UserReady MsrImmediate.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
    let w := skipState [4662, 4663] v
    (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 2⟩) : SailM Unit) s =
      if featureAt s.regs .FEAT_DIT then
        .ok () { w with regs := { v.regs with PSTATE :=
          { v.regs.PSTATE with DIT := BitVec.access x 0 } } }
      else .error (.User (.Error_Undefined ())) w := by
  let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
  let w := skipState [4662, 4663] v
  letI : Step.StepFacts := SveV1.stepSupplier
  have ok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500401F#32 := by decide
  let y : MsrImmediate.Fields := ⟨⟨3, x, 2⟩, ok x⟩
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr_imm (real := real)
    3 x 2 pc s _ hu rfl (MsrImmediate.extra_ok.encode_mask y) y.property.1 y.property.2) ?_
  have hv : btiFault v = false := hb
  have he (b : Bool) (p : Prog) : (EodCases.eodW b p).run v = p.run v := by
    cases b
    · rfl
    · simp only [EodCases.eodW, ↓reduceIte, _root_.IsaWitness.Std.Prog.run_test, hv,
        Bool.false_eq_true]
  change (EodCases.eodW _ (MsrImmediate.complete y)).run v = _
  rw [he, MsrImmediate.complete]
  have hc : (Call.sys (.accessCheck 0#2 3 4#4 x 2 31#5 0#1)).run v = .ok () v :=
    sysAccess_idle v hi 0 3 4 x 2 31 0
  refine Eq.trans (resume _ _ _ hc) ?_
  change (MsrImmediate.featureGate .FEAT_DIT .PSTATEField_DIT x).run w = _
  change (Prog.test (fun u => featureAt u.regs .FEAT_DIT)
    (MsrImmediate.writePState .PSTATEField_DIT x) undefinedExit).run w = _
  rw [_root_.IsaWitness.Std.Prog.run_test]
  have hf : featureAt w.regs .FEAT_DIT = featureAt s.regs .FEAT_DIT := rfl
  rw [hf]
  split
  · rw [MsrImmediate.writePState, _root_.IsaWitness.Std.Prog.run_call]
    have hw : (Call.sys (.writePState .PSTATEField_DIT x)).run w = .ok ()
        { w with regs := { v.regs with PSTATE :=
            { v.regs.PSTATE with DIT := BitVec.access x 0 } } } := by
      have h := SysTable.Dit.imm x w
      have bit : ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d := by decide
      rw [bit] at h
      exact h
    rw [hw]
    exact _root_.IsaWitness.Std.Prog.run_done _
  · exact _root_.IsaWitness.Std.Prog.run_raise _ _

end IsaWitness.Release.Export.TwoRunSystemImmediate
