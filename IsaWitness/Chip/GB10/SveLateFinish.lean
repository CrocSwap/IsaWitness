/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Forms.Sve.Cntb.Defs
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

public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Base.Run.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Cntb
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView RegistryV2.Sve SveFetchExample
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-- The sparse store setup reaches execution with SVE enabled at VL 128. -/
public theorem sve_late_gates {w : BitVec 32} {s0 sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn w)
    (init : s0.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs) :
    available sX.regs = true ∧
    streaming sX.regs = false ∧
    featureAt sX.regs .FEAT_SME = false ∧
    hostAt sX.regs = true ∧
    el2At sX.regs = true ∧
    VectorEnable.el2Blocked false sX.regs = false ∧
    el2TrapUsesFpen sX.regs = true ∧
    el2TrapFpenDisabled sX.regs = false ∧
    (hasEL3 sX.regs && VectorEnable.el3Blocked false sX.regs) = false ∧
    (hasEL3 sX.regs && el3TrapEnabled sX.regs) = false ∧
    featureAt sX.regs .FEAT_BTI = true ∧
    sX.regs.PSTATE.BTYPE = 0#2 ∧
    SimdLength.lengthAt sX.regs = 128 := by
  have on : available sX.regs = true := by
    have e := setup_field (fun r => available r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have norm : streaming sX.regs = false := by
    have e := setup_field (fun r => streaming r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have noSME : featureAt sX.regs .FEAT_SME = false := by
    have e := setup_field (fun r => featureAt r .FEAT_SME) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have host : hostAt sX.regs = true := by
    have e := setup_field (fun r => hostAt r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have el2 : el2At sX.regs = true := by
    have e := setup_field (fun r => el2At r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have block : VectorEnable.el2Blocked false sX.regs = false := by
    have e := setup_field (fun r => VectorEnable.el2Blocked false r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have uses : el2TrapUsesFpen sX.regs = true := by
    have e := setup_field (fun r => el2TrapUsesFpen r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have fpen : el2TrapFpenDisabled sX.regs = false := by
    have e := setup_field (fun r => el2TrapFpenDisabled r) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have ez : (hasEL3 sX.regs && VectorEnable.el3Blocked false sX.regs) = false := by
    have e := setup_field (fun r => (hasEL3 r && VectorEnable.el3Blocked false r)) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have fp : (hasEL3 sX.regs && el3TrapEnabled sX.regs) = false := by
    have e := setup_field (fun r => (hasEL3 r && el3TrapEnabled r)) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have hb : featureAt sX.regs .FEAT_BTI = true := by
    have e := setup_field (fun r => featureAt r .FEAT_BTI) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have bt : sX.regs.PSTATE.BTYPE = 0#2 := by
    have e := setup_field (fun r => r.PSTATE.BTYPE) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
      (fun _ => rfl) H reach
    rw [init] at e
    exact e.trans (by decide +kernel)
  have vl := length_frame H reach
  rw [init] at vl
  exact ⟨on,norm,noSME,host,el2,block,uses,fpen,ez,fp,hb,bt,vl.trans (by decide +kernel)⟩

end IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView
open Ld1bRegistry (bumps_mem)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-- The late-fault setup reaches the continuation with the same memory and only SEE changed in the register file. -/
public theorem sve_late_finish {w : BitVec 32} {s0 sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn w)
    (init : s0.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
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
    sve_late_gates H reach init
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
