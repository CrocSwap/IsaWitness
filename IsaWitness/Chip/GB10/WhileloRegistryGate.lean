/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Std.Forms.Sve.Whilelo.Binding
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.WhileloRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000


@[expose] public noncomputable def start := Ld1bRegistry.start 0 1
@[expose] public def fields : Fields := ⟨3,0,1,31,0⟩
public theorem encoding : encode fields = 0x25e01fe0#32 := by decide +kernel
public theorem ready : Ready whilelo start := by
  have h := Ld1bRegistry.ready 0 1
  exact ⟨h.el0,h.aarch64,h.aa64el0,by decide +kernel,(by intro _ he; cases he),
    h.noAArch32Above,h.implementationParameters,h.securityEncoding,h.census⟩


private noncomputable def dispatched : State := {start with regs := Register.SEE.set 1256 start.regs}

private theorem enabled_run (k : Nat → Prog) :
    ∃ u : State, u.regs = dispatched.regs ∧
      (withVL fun vl => gate true (EodCases.eodW true (checkSVE (k vl)))).run dispatched =
        (k 128).run u := by
  let a := BtiStep.bumpsState (lengthSites false dispatched.regs) dispatched
  let h := BtiStep.bumpsState (hostSites dispatched.regs) (bumpState 1710 a)
  let mid := BtiStep.bumpsState (el2Sites dispatched.regs) h
  have ar : a.regs = dispatched.regs := BtiStep.bumpsState_regs _ _
  refine ⟨mid,by simp only [mid,h,BtiStep.bumpsState_regs,bump_regs,ar],?_⟩
  have bti : btiFault dispatched = false := (by decide +kernel : btiFault (dispatched) = false)
  have norm : streaming dispatched.regs = false := (by decide +kernel : streaming (dispatched).regs = false)
  have noSME : featureAt dispatched.regs .FEAT_SME = false := (by decide +kernel : featureAt (dispatched).regs .FEAT_SME = false)
  have host : hostAt dispatched.regs = true := (by decide +kernel : hostAt (dispatched).regs = true)
  have el2 : el2At dispatched.regs = true := (by decide +kernel : el2At (dispatched).regs = true)
  have block : VectorEnable.el2Blocked false dispatched.regs = false := (by decide +kernel : VectorEnable.el2Blocked false (dispatched).regs = false)
  have uses : el2TrapUsesFpen dispatched.regs = true := (by decide +kernel : el2TrapUsesFpen (dispatched).regs = true)
  have fpen : el2TrapFpenDisabled dispatched.regs = false := (by decide +kernel : el2TrapFpenDisabled (dispatched).regs = false)
  have ez : (hasEL3 dispatched.regs && VectorEnable.el3Blocked false dispatched.regs) = false := (by decide +kernel : (hasEL3 (dispatched).regs && VectorEnable.el3Blocked false (dispatched).regs) = false)
  have fp : (hasEL3 dispatched.regs && el3TrapEnabled dispatched.regs) = false := (by decide +kernel : (hasEL3 (dispatched).regs && el3TrapEnabled (dispatched).regs) = false)
  have vl : lengthAt dispatched.regs = 128 := (by decide +kernel : lengthAt (dispatched).regs = 128)
  have gateOn : enabled dispatched.regs = true := (by decide +kernel : enabled (dispatched).regs = true)
  have btiA : btiFault a = false := by simpa only [btiFault,ar] using bti
  simp only [withVL,testRegs,Prog.run_test,norm,Bool.false_eq_true,ite_false,lengthSetup_run,
    Prog.run_peek,BtiStep.bumpsState_regs,vl,gate,gateOn,ite_true,EodCases.eodW,
    show btiFault (BtiStep.bumpsState (lengthSites false dispatched.regs) dispatched) = false from btiA,
    checkSVE,noSME,Bool.false_and,checkVectorMode,Prog.run_bump,askHost_run,bump_regs,
    host,checkVectorEL2,askEL2_run,el2,block,uses,fpen,checkVectorEL3,ez,checkEL3,fp]
  <;> rfl

public theorem to_finish :
    ∃ u : State, u.regs = Register.SEE.set 1256 start.regs ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc 0x25e01fe0#32 : SailM Unit) start =
          (finish (destination fields) 128 (width fields) (rsize fields) fields.rn fields.rm).run u := by

  obtain ⟨u,hr,step⟩ := enabled_run (fun vl =>
    finish (destination fields) vl (width fields) (rsize fields) fields.rn fields.rm)
  refine ⟨u,hr,?_⟩
  intro real _ pc
  rw [← encoding,(binding fields).dispatch real pc start (decide_eq_true ready.seeLt)]
  refine (decode_eq fields dispatched true ⟨ready.el0,ready.aarch64,ready.aa64el0,
    ready.noAArch32Above,ready.implementationParameters⟩ rfl).trans ?_
  unfold body
  exact step

end IsaWitness.Chip.GB10.WhileloRegistry
