/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Std.Forms.Sve.Ptrue.Decode
import all IsaWitness.Std.Forms.Sve.Ptrue.Decode
import all IsaWitness.Std.Forms.Sve.Ptrue.Binding
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.PtrueRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

@[expose] public section

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Chip.GB10.CntbRegistry (start)

def fields : Ptrue.Fields := ⟨3,31,0⟩

theorem encoding : Ptrue.encode fields = 0x25d8e3e0#32 := by decide +kernel

def row : Pattern model := ⟨ptrueKey,ptrue⟩

theorem row_mem : row ∈ patterns := by simp [patterns,row]

theorem row_active : row.active 0x25d8e3e0#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0x25d8e3e0#32 &&& ptrue.mask = ptrue.value
  decide +kernel⟩

def query : Query := ⟨0x25d8e3e0#32,-1,row,row_mem,row_active⟩

theorem ready : Ready ptrue start := by
  have h := (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«CNTD_R_S__» rfl rfl (by decide) (by intro _ h; cases h)
  refine ⟨rfl,rfl,h.aa64el0,by decide +kernel,(by intro k hk; cases hk),
    h.noAArch32Above,?_,?_,?_⟩
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

theorem query_ready : ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor start := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready | exfalso; revert hk; decide +kernel

noncomputable def dispatched : State :=
  {start with regs := Register.SEE.set 1456 start.regs}

theorem to_finish :
    ∃ u : State, u.regs = dispatched.regs ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
          (Ptrue.finish 0 128 64 31).run u := by
  let s := dispatched
  let a := BtiStep.bumpsState (lengthSites false s.regs) s
  let h := BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 a)
  let mid := BtiStep.bumpsState (el2Sites s.regs) h
  have ar : a.regs = s.regs := BtiStep.bumpsState_regs _ _
  refine ⟨mid,by simp only [mid,h,BtiStep.bumpsState_regs,bump_regs,ar,s],?_⟩
  intro real _ pc
  have r := ready
  change (__DecodeA64 (real := real) pc 0x25d8e3e0#32 : SailM Unit) start = _
  rw [← encoding,(Ptrue.binding fields).dispatch real pc start (decide_eq_true r.seeLt)]
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := by
    refine ⟨rfl,rfl,ready.aa64el0,ready.noAArch32Above,?_⟩
    have impl := ready.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  refine (Ptrue.decode_eq fields s true cfg rfl).trans ?_
  have bti : btiFault s = false := (by decide +kernel : btiFault dispatched = false)
  have norm : streaming s.regs = false := (by decide +kernel : streaming dispatched.regs = false)
  have noSME : featureAt s.regs .FEAT_SME = false := (by decide +kernel : featureAt dispatched.regs .FEAT_SME = false)
  have host : hostAt s.regs = true := (by decide +kernel : hostAt dispatched.regs = true)
  have el2 : el2At s.regs = true := (by decide +kernel : el2At dispatched.regs = true)
  have block : VectorEnable.el2Blocked false s.regs = false := (by decide +kernel : VectorEnable.el2Blocked false dispatched.regs = false)
  have uses : el2TrapUsesFpen s.regs = true := (by decide +kernel : el2TrapUsesFpen dispatched.regs = true)
  have fpen : el2TrapFpenDisabled s.regs = false := (by decide +kernel : el2TrapFpenDisabled dispatched.regs = false)
  have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false := (by decide +kernel : (hasEL3 dispatched.regs && VectorEnable.el3Blocked false dispatched.regs) = false)
  have fp : (hasEL3 s.regs && el3TrapEnabled s.regs) = false := (by decide +kernel : (hasEL3 dispatched.regs && el3TrapEnabled dispatched.regs) = false)
  have vl : lengthAt s.regs = 128 := (by decide +kernel : lengthAt dispatched.regs = 128)
  have gateOn : enabled s.regs = true := (by decide +kernel : enabled dispatched.regs = true)
  have btiA : btiFault a = false := by simpa only [btiFault,ar] using bti
  simp only [Ptrue.body,withVL,testRegs,Prog.run_test,norm,Bool.false_eq_true,ite_false,lengthSetup_run,
    Prog.run_peek,BtiStep.bumpsState_regs,vl,gate,gateOn,ite_true,EodCases.eodW,
    show btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false from btiA,
    checkSVE,noSME,Bool.false_and,checkVectorMode,Prog.run_bump,askHost_run,bump_regs,
    host,checkVectorEL2,askEL2_run,el2,block,uses,fpen,checkVectorEL3,ez,checkEL3,fp]
  <;> rfl

end
end IsaWitness.Chip.GB10.PtrueRegistry
