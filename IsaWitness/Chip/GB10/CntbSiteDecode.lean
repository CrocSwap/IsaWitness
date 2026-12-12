/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteGates
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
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
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView RegistryV2.Sve SveFetchExample
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

public theorem cntb_site_decode {s0 sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn 0x0420e3e6#32)
    (init : s0.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 }) :
    ∃ t, t.regs.gpr[6] = 16#64 ∧ ∀ (real : Type) [SailReal real] (pc : Int),
      (__DecodeA64 (real := real) pc 0x0420e3e6#32 : SailM Unit) sX = .ok () t := by
  let s : State := {sX with regs := Register.SEE.set cntb.seeIndex sX.regs}
  have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := v2_see_config ready _
  let x : Fields := ⟨0#4,31#5,6#5⟩
  obtain ⟨on0,norm0,noSME0,host0,el20,block0,uses0,fpen0,ez0,fp0,hb0,bt0,vl0⟩ :=
    sve_site_gates H reach init
  have on : available s.regs = true := on0
  have norm : streaming s.regs = false := norm0
  have noSME : featureAt s.regs .FEAT_SME = false := noSME0
  have host : hostAt s.regs = true := host0
  have el2 : el2At s.regs = true := el20
  have block : VectorEnable.el2Blocked false s.regs = false := block0
  have uses : el2TrapUsesFpen s.regs = true := uses0
  have fpen : el2TrapFpenDisabled s.regs = false := fpen0
  have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false := ez0
  have fp : (hasEL3 s.regs && el3TrapEnabled s.regs) = false := fp0
  have hb : featureAt s.regs .FEAT_BTI = true := hb0
  have bt : s.regs.PSTATE.BTYPE = 0#2 := bt0
  have bti : btiFault s = false := by simp [btiFault,bt]
  let mid := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have route : (body true x).run s = (finish 0#4 31#5 6#5).run mid := by
    simp only [body, testRegs, Prog.run_test, on, ite_true, EodCases.eodW, bti, Bool.false_eq_true, ite_false,
      checkSVE, norm, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
      host, checkVectorEL2, askEL2_run, BtiStep.bumpsState_regs, el2, block, uses, fpen,
      checkVectorEL3, ez, checkEL3, fp]
    <;> rfl
  obtain ⟨t,hr,regs⟩ := finish_returns 0#4 31#5 6#5 mid
  have result := route.trans hr
  refine ⟨t,?_,?_⟩
  · have same : mid.regs = s.regs := by
      simp only [mid,BtiStep.bumpsState_regs,bump_regs]
    rw [regs,same]
    have vl : SimdLength.lengthAt s.regs = 128 := vl0
    have count : countValue 0#4 31#5 s.regs = 16#64 := by
      unfold countValue
      rw [vl]
      exact rfl
    rw [count]
    simp [Forms.AddSubShift.writeX64]
  · intro real _ pc
    have enc : encode x = 0x0420e3e6#32 := by change encode ⟨0#4,31#5,6#5⟩ = _; decide +kernel
    rw [← enc,(binding x).dispatch real pc sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x s true cfg hb).trans result

end IsaWitness.Chip.GB10
