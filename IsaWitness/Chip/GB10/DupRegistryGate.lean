/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupRegistryReady
public import IsaWitness.Std.Forms.Sve.Dup.Decode
import all IsaWitness.Std.Forms.Sve.Dup.Decode
import all IsaWitness.Std.Forms.Sve.Dup.Binding
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.DupRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

@[expose] public section

noncomputable def dispatched : State :=
  {start with regs := Register.SEE.set 1441 (start).regs}

theorem bumps_mem (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem ∧ (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem to_finish :
    ∃ u : State, u.regs = (dispatched).regs ∧ u.mem = (start).mem ∧
      u.events = (start).events ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start) =
          (finish 0 128 64 0).run u := by
  let s := dispatched
  let a := BtiStep.bumpsState (lengthSites false s.regs) s
  let h := BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 a)
  let mid := BtiStep.bumpsState (el2Sites s.regs) h
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  have ma := bumps_mem (lengthSites false s.regs) s
  have mh := bumps_mem (hostSites s.regs) (bumpState 1710 a)
  have mm := bumps_mem (el2Sites s.regs) h
  refine ⟨mid,by simp only [mid,h,BtiStep.bumpsState_regs,bump_regs,ar,s],
    mm.1.trans (mh.1.trans ma.1),mm.2.trans (mh.2.trans ma.2),?_⟩
  intro real _ pc
  have r := ready
  change (__DecodeA64 (real := real) pc 0x05e03800#32 : SailM Unit) (start) = _
  rw [← encoding,(binding fields).dispatch real pc (start) (decide_eq_true r.seeLt)]
  refine (decode_eq fields s true ⟨r.el0,r.aarch64,r.aa64el0,r.noAArch32Above,r.implementationParameters⟩ rfl).trans ?_
  have bti : btiFault s = false := (by decide +kernel : btiFault (dispatched) = false)
  have norm : streaming s.regs = false := (by decide +kernel : streaming (dispatched).regs = false)
  have noSME : featureAt s.regs .FEAT_SME = false := (by decide +kernel : featureAt (dispatched).regs .FEAT_SME = false)
  have host : hostAt s.regs = true := (by decide +kernel : hostAt (dispatched).regs = true)
  have el2 : el2At s.regs = true := (by decide +kernel : el2At (dispatched).regs = true)
  have block : VectorEnable.el2Blocked false s.regs = false := (by decide +kernel : VectorEnable.el2Blocked false (dispatched).regs = false)
  have uses : el2TrapUsesFpen s.regs = true := (by decide +kernel : el2TrapUsesFpen (dispatched).regs = true)
  have fpen : el2TrapFpenDisabled s.regs = false := (by decide +kernel : el2TrapFpenDisabled (dispatched).regs = false)
  have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false := (by decide +kernel : (hasEL3 (dispatched).regs && VectorEnable.el3Blocked false (dispatched).regs) = false)
  have fp : (hasEL3 s.regs && el3TrapEnabled s.regs) = false := (by decide +kernel : (hasEL3 (dispatched).regs && el3TrapEnabled (dispatched).regs) = false)
  have vl : lengthAt s.regs = 128 := (by decide +kernel : lengthAt (dispatched).regs = 128)
  have gateOn : enabled s.regs = true := (by decide +kernel : enabled (dispatched).regs = true)
  have btiA : btiFault a = false := by simpa only [btiFault,ar] using bti
  simp only [body,withVL,testRegs,Prog.run_test,norm,Bool.false_eq_true,ite_false,lengthSetup_run,
    Prog.run_peek,BtiStep.bumpsState_regs,vl,gate,gateOn,ite_true,EodCases.eodW,
    show btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false from btiA,
    checkSVE,noSME,Bool.false_and,checkVectorMode,Prog.run_bump,askHost_run,bump_regs,
    host,checkVectorEL2,askEL2_run,el2,block,uses,fpen,checkVectorEL3,ez,checkEL3,fp]
  <;> rfl

end
end IsaWitness.Chip.GB10.DupRegistry
