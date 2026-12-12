/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteGates
public import IsaWitness.Chip.GB10.WhileloFinishReturns
public import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Std.Forms.Sve.Whilelo.Binding
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Whilelo
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

public theorem whilelo_site_decode (x : Fields) {s0 sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn (encode x))
    (init : s0.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 }) :
    ∃ t, ∀ (real : Type) [SailReal real] (pc : Int),
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) sX = .ok () t := by
  let s : State := {sX with regs := Register.SEE.set whilelo.seeIndex sX.regs}
  have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := v2_see_config ready _
  obtain ⟨on0,norm0,noSME0,host0,el20,block0,uses0,fpen0,ez0,fp0,hb0,bt0,_⟩ :=
    sve_site_gates H reach init
  have on : enabled s.regs = true := on0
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
  let a := BtiStep.bumpsState (lengthSites false s.regs) s
  let mid := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 a))
  obtain ⟨t,_,_,hr,_⟩ := whilelo_finish_returns (destination x) (lengthAt s.regs).toNat
    (width x) (rsize x) x.rn x.rm mid
  have route : (body true x).run s =
      (finish (destination x) (lengthAt s.regs).toNat (width x) (rsize x) x.rn x.rm).run mid := by
    have bti' : btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false := by
      simp [btiFault, BtiStep.bumpsState_regs, bt]
    simp only [body, withVL, testRegs, Prog.run_test, norm, Bool.false_eq_true, ite_false,
      lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, gate, on, ite_true, EodCases.eodW, bti',
      checkSVE, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
      host, checkVectorEL2, askEL2_run, el2, block, uses, fpen, checkVectorEL3, ez, checkEL3, fp]
    <;> rfl
  refine ⟨t,?_⟩
  intro real _ pc
  rw [(binding x).dispatch real pc sX (decide_eq_true ready.seeLt)]
  exact (decode_eq x s true cfg hb).trans (route.trans hr)

end IsaWitness.Chip.GB10
