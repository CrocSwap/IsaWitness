/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteGates
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView
open Ld1bRegistry (bumps_mem)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

public theorem sve_site_finish {w : BitVec 32} {s0 sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn w)
    (init : s0.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 })
    (see : Int) (finish : Nat → Prog) :
    ∃ u : State, u.regs = Register.SEE.set see sX.regs ∧ u.mem = sX.mem ∧
      (withVL fun vl => gate true (EodCases.eodW true (checkSVE (finish vl)))).run
        {sX with regs := Register.SEE.set see sX.regs} = (finish 128).run u := by
  let s : State := {sX with regs := Register.SEE.set see sX.regs}
  let a := BtiStep.bumpsState (lengthSites false s.regs) s
  let h := BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 a)
  let mid := BtiStep.bumpsState (el2Sites s.regs) h
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  have ma := bumps_mem (lengthSites false s.regs) s
  have mh := bumps_mem (hostSites s.regs) (bumpState 1710 a)
  have mm := bumps_mem (el2Sites s.regs) h
  refine ⟨mid,by simp only [mid,h,BtiStep.bumpsState_regs,bump_regs,ar,s],
    mm.1.trans (mh.1.trans ma.1),?_⟩
  obtain ⟨on0,norm0,noSME0,host0,el20,block0,uses0,fpen0,ez0,fp0,hb0,bt0,vl0⟩ :=
    sve_site_gates H reach init
  have gateOn : enabled s.regs = true := on0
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
  have vl : lengthAt s.regs = 128 := vl0
  change (withVL fun n => gate true (EodCases.eodW true (checkSVE (finish n)))).run s = _
  have btiA : btiFault a = false := by simpa only [btiFault,ar] using bti
  simp only [withVL,testRegs,Prog.run_test,norm,Bool.false_eq_true,ite_false,lengthSetup_run,
    Prog.run_peek,BtiStep.bumpsState_regs,vl,gate,gateOn,ite_true,EodCases.eodW,
    show btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false from btiA,
    checkSVE,noSME,Bool.false_and,checkVectorMode,Prog.run_bump,askHost_run,bump_regs,
    host,checkVectorEL2,askEL2_run,el2,block,uses,fpen,checkVectorEL3,ez,checkEL3,fp]
  <;> rfl

end IsaWitness.Chip.GB10
