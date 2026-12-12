/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrUnallocatedReady
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.St1bBrUnallocated
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 380000

@[expose] public section

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Chip.GB10.CntbRegistry (start)

theorem rejected (bti : Bool) :
    (BtiStep.decodePrefix st1bBr.seeIndex [] (St1bBr.body bti fields)).run start =
      .error (.User (.Error_Undefined ())) exitState := by
  rw [BtiStep.decodePrefix,Prog.run_setRegs]
  change (St1bBr.body bti fields).run dispatched = _
  have norm : streaming dispatched.regs = false := by decide +kernel
  have on : enabled dispatched.regs = true := by decide +kernel
  have bt : btiFault exitState = false := by
    simp only [btiFault,exit_frame.1]
    exact (by decide +kernel : btiFault dispatched = false)
  have rm : (fields.rm == 31#5) = true := rfl
  have undef (u : State) : undefinedBody.run u = .error (.User (.Error_Undefined ())) u := rfl
  cases bti <;> simp only [St1bBr.body,withVL,testRegs,Prog.run_test,norm,
    Bool.false_eq_true,ite_false,lengthSetup_run,Prog.run_peek,BtiStep.bumpsState_regs,
    gate,on,ite_true,rm,EodCases.eodW,show btiFault (BtiStep.bumpsState
      (lengthSites false dispatched.regs) dispatched) = false from bt] <;> exact undef exitState

end
end IsaWitness.Chip.GB10.St1bBrUnallocated
