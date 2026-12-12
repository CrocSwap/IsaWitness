/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.SveAccess.Trap.Defs
import all IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10.CntbRegistry
open S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

private theorem body_trap :
    let s := {s1 with regs := Register.SEE.set 1346 s1.regs}
    let u := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
    (body true ⟨0#4,31#5,0#5⟩).run s =
      (enterTrap .Exception_SVEAccessTrap 0#25 EL3).run u := by
  intro s u
  have on : available s.regs = true := by decide +kernel
  have bti : btiFault s = false := by decide +kernel
  have norm : streaming s.regs = false := by decide +kernel
  have noSME : featureAt s.regs .FEAT_SME = false := by decide +kernel
  have host : hostAt s.regs = true := by decide +kernel
  have el2 : el2At s.regs = true := by decide +kernel
  have block : VectorEnable.el2Blocked false s.regs = false := by decide +kernel
  have uses : el2TrapUsesFpen s.regs = true := by decide +kernel
  have fpen : el2TrapFpenDisabled s.regs = false := by decide +kernel
  have ez : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = true := by decide +kernel
  have undef3 : el3TrapUndefined s.regs = false := by decide +kernel
  simp only [body, testRegs, Prog.run_test, on, ite_true, EodCases.eodW, bti, Bool.false_eq_true, ite_false,
    checkSVE, norm, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
    host, checkVectorEL2, askEL2_run, BtiStep.bumpsState_regs, el2, block, uses, fpen,
    checkVectorEL3, ez, undef3]
  <;> rfl

end IsaWitness.Chip.GB10.CntbRegistry
