/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntb.Decode
public import IsaWitness.Std.Forms.Sve.Cntb.Encode
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Forms.AddSubShift.Core
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Cntb
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

/-- CNTB X0, ALL counts sixteen bytes at the GB10 vector length. -/
public theorem cntbPilot :
    let base := vheWitness (-1)
    let r := Register.CPTR_EL3.set (_update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get base.regs) 1#1) base.regs
    let enabled := Register.CPTR_EL2.set (_update_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get r) 3#2) r
    let s : State := {base with regs := enabled}
    encode ⟨0#4,31#5,0#5⟩ = 0x0420e3e0#32 ∧
    ReadyBtiStep.ExecutionConfig s.regs ∧
    ∃ t, decode_CNTB_R_S__ 0#2 0#4 31#5 0#5 s = .ok () t ∧
      (body true ⟨0#4,31#5,0#5⟩).run s = .ok () t ∧ t.regs.gpr[0] = 16#64 := by
  intro base r enabled s
  have ready := (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«CNTD_R_S__» rfl rfl (by decide) (by intro _ h; cases h)
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := by
    refine ⟨rfl,rfl,ready.aa64el0,ready.noAArch32Above,?_⟩
    have impl := ready.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  refine ⟨rfl,cfg,?_⟩
  let x : Fields := ⟨0#4,31#5,0#5⟩
  let start := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have route : (body true x).run s = (finish 0#4 31#5 0#5).run start := by
    have on : available s.regs = true := by decide +kernel
    have bti : btiFault s = false := by decide +kernel
    have norm : streaming s.regs = false := by decide +kernel
    have noSME : featureAt s.regs .FEAT_SME = false := by decide +kernel
    have host : hostAt s.regs = true := by decide +kernel
    have el2 : el2At s.regs = true := by decide +kernel
    have block : VectorEnable.el2Blocked false s.regs = false := by decide +kernel
    have uses : el2TrapUsesFpen s.regs = true := by decide +kernel
    have fpen : el2TrapFpenDisabled s.regs = false := by decide +kernel
    have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false := by decide +kernel
    have fp : (hasEL3 s.regs && el3TrapEnabled s.regs) = false := by decide +kernel
    simp only [body, testRegs, Prog.run_test, on, ite_true, EodCases.eodW, bti, Bool.false_eq_true, ite_false,
      checkSVE, norm, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
      host, checkVectorEL2, askEL2_run, BtiStep.bumpsState_regs, el2, block, uses, fpen,
      checkVectorEL3, ez, checkEL3, fp]
    <;> rfl
  obtain ⟨t,hr,regs⟩ := finish_returns 0#4 31#5 0#5 start
  have result := route.trans hr
  refine ⟨t,(decode_eq x s true cfg rfl).trans result,result,?_⟩
  have same : start.regs = s.regs := by
    simp only [start, BtiStep.bumpsState_regs, bump_regs]
  rw [regs,same]
  have vl : SimdLength.lengthAt s.regs = 128 := by
    unfold s enabled r base
    decide +kernel
  simp only [countValue,vl]
  rfl

end IsaWitness.Chip.GB10
