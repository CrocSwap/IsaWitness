/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.Forms.Sve.St1bBr.Binding
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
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

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.St1bBrRegistry.Wide
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

@[expose] public section

def fields : Forms.Sve.St1bBr.Fields := ⟨3,0,0,0,0⟩
theorem encoding : Forms.Sve.St1bBr.encode fields = 0xe4604000#32 := by decide +kernel
theorem row_active : row.active 0xe4604000#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0xe4604000#32 &&& st1bBr.mask = st1bBr.value
  decide +kernel⟩
def query : Query := ⟨0xe4604000#32,-1,row,row_mem,row_active⟩

noncomputable def start (mask : BitVec 16) (base : BitVec 64) : State :=
  {CntbRegistry.start with regs := SimdReg.updateZ 0 0x11223344556677cd88776655443322ab#2048 (setup mask base CntbRegistry.start.regs)}

theorem ready (mask : BitVec 16) (base : BitVec 64) : Ready st1bBr (start mask base) := by
  have h := CntbRegistry.ready
  refine ⟨h.el0,h.aarch64,h.aa64el0,?_,(by intro k hk; cases hk),h.noAArch32Above,?_,?_,?_⟩
  · exact Int.lt_trans h.seeLt (by decide +kernel : cntb.seeIndex < st1bBr.seeIndex)
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

theorem query_ready (mask : BitVec 16) (base : BitVec 64) :
    ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor (start mask base) := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready mask base | exfalso; revert hk; decide +kernel
noncomputable def dispatched (m : BitVec 16) (b : BitVec 64) : State :=
  {start m b with regs := Register.SEE.set 2095 (start m b).regs}

theorem to_finish (m : BitVec 16) (b : BitVec 64) :
    ∃ u : State, u.regs = (dispatched m b).regs ∧ u.mem = (start m b).mem ∧
      u.events = (start m b).events ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start m b) =
          (finish fields 128).run u := by
  let s := dispatched m b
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
  have r := ready m b
  change (__DecodeA64 (real := real) pc 0xe4604000#32 : SailM Unit) (start m b) = _
  rw [← encoding,(binding fields).dispatch real pc (start m b) (decide_eq_true r.seeLt)]
  refine (decode_eq fields s true ⟨r.el0,r.aarch64,r.noAArch32Above,r.aa64el0,
    r.securityEncoding,r.implementationParameters⟩ rfl).trans ?_
  have bti : btiFault s = false := (by decide +kernel : btiFault (dispatched 0 0) = false)
  have norm : streaming s.regs = false := (by decide +kernel : streaming (dispatched 0 0).regs = false)
  have noSME : featureAt s.regs .FEAT_SME = false := (by decide +kernel : featureAt (dispatched 0 0).regs .FEAT_SME = false)
  have host : hostAt s.regs = true := (by decide +kernel : hostAt (dispatched 0 0).regs = true)
  have el2 : el2At s.regs = true := (by decide +kernel : el2At (dispatched 0 0).regs = true)
  have block : VectorEnable.el2Blocked false s.regs = false := (by decide +kernel : VectorEnable.el2Blocked false (dispatched 0 0).regs = false)
  have uses : el2TrapUsesFpen s.regs = true := (by decide +kernel : el2TrapUsesFpen (dispatched 0 0).regs = true)
  have fpen : el2TrapFpenDisabled s.regs = false := (by decide +kernel : el2TrapFpenDisabled (dispatched 0 0).regs = false)
  have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false := (by decide +kernel : (hasEL3 (dispatched 0 0).regs && VectorEnable.el3Blocked false (dispatched 0 0).regs) = false)
  have fp : (hasEL3 s.regs && el3TrapEnabled s.regs) = false := (by decide +kernel : (hasEL3 (dispatched 0 0).regs && el3TrapEnabled (dispatched 0 0).regs) = false)
  have vl : lengthAt s.regs = 128 := (by decide +kernel : lengthAt (dispatched 0 0).regs = 128)
  have gateOn : enabled s.regs = true := (by decide +kernel : enabled (dispatched 0 0).regs = true)
  have btiA : btiFault a = false := by simpa only [btiFault,ar] using bti
  simp only [body,show (fields.rm == 31#5) = false from rfl,withVL,testRegs,Prog.run_test,norm,Bool.false_eq_true,ite_false,lengthSetup_run,
    Prog.run_peek,BtiStep.bumpsState_regs,vl,gate,gateOn,ite_true,EodCases.eodW,
    show btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false from btiA,
    checkSVE,noSME,Bool.false_and,checkVectorMode,Prog.run_bump,askHost_run,bump_regs,
    host,checkVectorEL2,askEL2_run,el2,block,uses,fpen,checkVectorEL3,ez,checkEL3,fp]
  <;> rfl

end
end IsaWitness.Chip.GB10.St1bBrRegistry.Wide
