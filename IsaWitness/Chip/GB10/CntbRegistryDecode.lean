/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Forms.Sve.Cntb.Binding
import all IsaWitness.Chip.GB10.S3StoreOkSat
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
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

/-- Dispatch writes SEE before running the selected CNTB case. -/
public theorem decoded :
    ∃ t, t.regs.gpr[0] = 16#64 ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc 0x0420e3e0#32 : SailM Unit) start = .ok () t := by
  let s : State := {start with regs := Register.SEE.set 1346 start.regs}
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := by
    refine ⟨rfl,rfl,ready.aa64el0,ready.noAArch32Above,?_⟩
    have impl := ready.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  let x : Fields := ⟨0#4,31#5,0#5⟩
  let mid := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have route : (body true x).run s = (finish 0#4 31#5 0#5).run mid := by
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
  obtain ⟨t,hr,regs⟩ := finish_returns 0#4 31#5 0#5 mid
  have result := route.trans hr
  refine ⟨t,?_,?_⟩
  · have same : mid.regs = s.regs := by
      simp only [mid,BtiStep.bumpsState_regs,bump_regs]
    rw [regs,same]
    have vl : SimdLength.lengthAt s.regs = 128 := by decide +kernel
    simp only [countValue,vl]
    rfl
  · intro real _ pc
    have enc : encode x = 0x0420e3e0#32 := cntbPilot.1
    rw [← enc,(binding x).dispatch real pc start (decide_eq_true ready.seeLt)]
    exact (decode_eq x s true cfg rfl).trans result

end IsaWitness.Chip.GB10.CntbRegistry
