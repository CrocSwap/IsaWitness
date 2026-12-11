/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.BranchNoMEWitness
import all IsaWitness.Std.Forms.Sve.PredicateCount
import all IsaWitness.Std.Forms.Sve.CountResult
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import Sail.AbstractRealRat

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Chip.GB10
open IsaWitness.Std.Forms.Sve.Cntd
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.Std.Regime
set_option maxRecDepth 16000
set_option autoImplicit false
set_option maxHeartbeats 400000

@[expose] noncomputable def cntdFixture : State :=
  let base := vheWitness (-1)
  let cptr := _update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get base.regs) 1#1
  {base with regs := Register.CPTR_EL3.set cptr base.regs}
@[expose] def cntdFixtureFields : Fields := ⟨0#4, 31#5, 0#5⟩
noncomputable def cntdFixtureProgram : Prog := (spec.cases[1]'(by decide +kernel)).prog Rat cntdFixtureFields

theorem cntdFixtureWord : encode cntdFixtureFields = 0x04e0e3e0#32 := rfl

private noncomputable def initial : State := {cntdFixture with regs := Register.SEE.set form.seeIndex cntdFixture.regs}
private theorem features : available initial.regs = true := by decide +kernel
private theorem bti : btiFault initial = false := by decide +kernel
private theorem normalMode : streaming initial.regs = false := by decide +kernel
private theorem noSME : featureAt initial.regs .FEAT_SME = false := by decide +kernel
private theorem hostPath : hostAt initial.regs = true := by decide +kernel
private theorem active : el2At initial.regs = true := by decide +kernel
private theorem noZ : VectorEnable.el2Blocked false initial.regs = false := by decide +kernel
private theorem useFpen : el2TrapUsesFpen initial.regs = true := by decide +kernel
private theorem noFP2 : el2TrapFpenDisabled initial.regs = false := by decide +kernel
private theorem noZ3 : VectorEnable.el3Blocked false initial.regs = false := by decide +kernel
private theorem noFP3 : el3TrapEnabled initial.regs = false := by decide +kernel
private theorem length : lengthAt initial.regs = 128 := by
  unfold lengthAt
  rw [normalMode]
  decide +kernel

private theorem count : countValue cntdFixtureFields.imm4 cntdFixtureFields.pattern initial.regs = 2#64 := by
  unfold countValue
  rw [length]
  change integer_subrange (2 *i (0 + 1)) 63 0 = 2#64
  rfl

private theorem program_eq : cntdFixtureProgram = BtiStep.decodePrefix form.seeIndex [] (body true cntdFixtureFields) := by
  unfold cntdFixtureProgram spec EodCases.spec EodCases.cases
  rfl

private theorem afterBti : (body true cntdFixtureFields).run initial =
    (checkSVE (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd)).run initial := by
  simp only [body, testRegs, Prog.run_test, features, ite_true, EodCases.eodW, bti,
    Bool.false_eq_true, ite_false]

private theorem afterHost :
    (checkSVE (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd)).run initial =
      (checkVectorEL2 false (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd)).run
        (BtiStep.bumpsState (hostSites initial.regs) (bumpState 1710 initial)) := by
  simp only [checkSVE, normalMode, testRegs, Prog.run_test, Bool.false_eq_true, ite_false,
    noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs, hostPath, ite_true]

private theorem afterAccess :
    let host := BtiStep.bumpsState (hostSites initial.regs) (bumpState 1710 initial)
    let t := BtiStep.bumpsState (el2Sites initial.regs) host
    (checkVectorEL2 false (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd)).run host =
      (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd).run t := by
  dsimp only
  simp only [checkVectorEL2, askEL2_run, BtiStep.bumpsState_regs, bump_regs, active, ite_true,
    testRegs, Prog.run_test, noZ, useFpen, noFP2, Bool.false_eq_true, ite_false, checkVectorEL3,
    noZ3, Bool.and_false, checkEL3, noFP3]

private theorem prefixRun : cntdFixtureProgram.run cntdFixture = (body true cntdFixtureFields).run initial := by
  simp only [program_eq, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, BtiStep.bumpsState, List.foldl_nil, initial]

private theorem finishAt :
    let host := BtiStep.bumpsState (hostSites initial.regs) (bumpState 1710 initial)
    let access := BtiStep.bumpsState (el2Sites initial.regs) host
    ∃ t, (finish cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd).run access = .ok () t ∧
      t.regs = Forms.AddSubShift.writeX64 cntdFixtureFields.rd 2#64 initial.regs := by
  let host := BtiStep.bumpsState (hostSites initial.regs) (bumpState 1710 initial)
  let access := BtiStep.bumpsState (el2Sites initial.regs) host
  have same : access.regs = initial.regs := by simp only [access, host, BtiStep.bumpsState_regs, bump_regs]
  obtain ⟨t, ran, regs⟩ := finish_returns cntdFixtureFields.imm4 cntdFixtureFields.pattern cntdFixtureFields.rd access
  refine ⟨t, ran, ?_⟩
  rw [regs, same, count]

theorem cntdFixtureRun :
    ∃ t, cntdFixtureProgram.run cntdFixture = .ok () t ∧
      Forms.AddSubShift.rd64 0#5 t.regs = 2#64 ∧ t.regs._PC = cntdFixture.regs._PC := by
  obtain ⟨t, ran, regs⟩ := finishAt
  have exec : cntdFixtureProgram.run cntdFixture = .ok () t :=
    prefixRun.trans (afterBti.trans (afterHost.trans (afterAccess.trans ran)))
  refine ⟨t, exec, ?_, ?_⟩
  · rw [regs]
    rfl
  · rw [regs]
    rfl


theorem cntdFixtureMatches : MatchesChipFull gb10 cntdFixture.regs :=
  (vheWitnessMatches (-1)).full

theorem cntdFixtureReady : UserReady form cntdFixture := by
  obtain ⟨el, nrw, aa64, upper, lower, higher, impl, security, census⟩ :=
    branchFixtureReady form (by decide +kernel) (by decide +kernel)
  obtain ⟨debug, pmu, pa, zeroBlock, brbe, rme, ⟨res0, mair, gpt, realm⟩⟩ := census
  exact ⟨el, nrw, aa64, upper, lower, higher, impl, security,
    ⟨debug, pmu, pa, zeroBlock, brbe, rme, ⟨res0, mair, gpt, realm⟩⟩⟩

end IsaWitness.Chip.GB10
end
