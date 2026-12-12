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
import all IsaWitness.Chip.GB10.WhileloByteMask
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Base.Run.Defs
import IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Forms.Sve.Whilelo.Scan
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Whilelo
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000


private theorem finish_zero (pd : Fin 16) (rn : BitVec 5) (s : State)
    (lhs : operand 64 rn s.regs = 0#64) (rhs : operand 64 2 s.regs = 0#64) :
    ∃ t, (finish pd 128 8 64 rn 2).run s = .ok () t ∧ t.regs._P[pd].setWidth 16 = 0#16 ∧
      (t.regs.PSTATE.N,t.regs.PSTATE.Z,t.regs.PSTATE.C,t.regs.PSTATE.V) = (0#1,1#1,1#1,0#1) := by
  let v := bumpState 5232 s
  obtain ⟨init,hi⟩ := undef_pure (.bits 16) trivial (nextLabel 5232 s) v
  rw [finish,Prog.run_peek,Prog.run_peek,lhs,rhs,Prog.run_choose]
  change ∃ t, (match (Undef.bits 16).run (nextLabel 5232 s) v with
    | .ok z w => (Prog.skip (fun _ => List.replicate 16 5233) (commit pd 8 (generate 16 1 0#64 0#64 z))).run w
    | .error e w => .error e w) = .ok () t ∧ _
  rw [hi]
  change ∃ t, (Prog.skip (fun _ => List.replicate 16 5233)
    (commit pd 8 (generate 16 1 0#64 0#64 init))).run v = .ok () t ∧ _
  rw [Prog.run_skip,WhileloRegistry.byte_mask,commit,Prog.run_setRegs]
  obtain ⟨t,ok,bits,ps⟩ := WhileloRegistry.write_zero pd
    {skipState (List.replicate 16 5233) v with regs := Forms.AddSubImm.setNZCV (flags (Sail.BitVec.castWidth (Ones (n := 16))) 0#16 8) (skipState (List.replicate 16 5233) v).regs}
  refine ⟨t,ok,bits,?_⟩
  rw [ps, show flags (Sail.BitVec.castWidth (Ones (n := 16))) 0#16 8 = 6#4 by decide +kernel]
  rfl

open SveFetchExample
public theorem whilelo_site_byte (rn : BitVec 5) (pd : BitVec 4) (hn : rn = 31 ∨ rn = 6) {s0 sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn (encode ⟨0,2,1,rn,pd⟩))
    (init : s0.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 }) :
    ∃ t, t.regs._P[destination ⟨0,2,1,rn,pd⟩].setWidth 16 = 0#16 ∧
      (t.regs.PSTATE.N,t.regs.PSTATE.Z,t.regs.PSTATE.C,t.regs.PSTATE.V) = (0#1,1#1,1#1,0#1) ∧ ∀ (real : Type) [SailReal real] (pc : Int),
      (__DecodeA64 (real := real) pc (encode ⟨0,2,1,rn,pd⟩) : SailM Unit) sX = .ok () t := by
  let x : Fields := ⟨0,2,1,rn,pd⟩
  let s : State := {sX with regs := Register.SEE.set whilelo.seeIndex sX.regs}
  have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
  have cfg : ReadyBtiStep.ExecutionConfig s.regs := v2_see_config ready _
  obtain ⟨on0,norm0,noSME0,host0,el20,block0,uses0,fpen0,ez0,fp0,hb0,bt0,vl⟩ :=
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
  have route : (body true x).run s =
      (finish (destination x) (lengthAt s.regs).toNat (width x) (rsize x) x.rn x.rm).run mid := by
    have bti' : btiFault (BtiStep.bumpsState (lengthSites false s.regs) s) = false := by
      simp [btiFault, BtiStep.bumpsState_regs, bt]
    simp only [body, withVL, testRegs, Prog.run_test, norm, Bool.false_eq_true, ite_false,
      lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, gate, on, ite_true, EodCases.eodW, bti',
      checkSVE, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
      host, checkVectorEL2, askEL2_run, el2, block, uses, fpen, checkVectorEL3, ez, checkEL3, fp]
    <;> rfl
  have gpr := setup_field (fun r => r.gpr) ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
    (fun _ => rfl) H reach
  have midRegs : mid.regs = s.regs := by simp only [mid,a,BtiStep.bumpsState_regs,bump_regs]
  have source (n : BitVec 5) : operand 64 n mid.regs = operand 64 n
      (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) := by
    have r : mid.regs.gpr = s0.regs.gpr := by rw [midRegs]; exact gpr
    rw [init] at r
    simp only [operand,r]
  have lhs : operand 64 rn mid.regs = 0#64 := by
    rw [source]
    rcases hn with rfl | rfl
    · rfl
    · exact WhileloRegistry.inputs.2
  obtain ⟨t,hr,bits,nz⟩ := finish_zero (destination x) rn mid lhs ((source 2).trans WhileloRegistry.inputs.1)
  have len : lengthAt s.regs = 128 := vl
  rw [len] at route
  refine ⟨t,bits,nz,?_⟩
  intro real _ pc
  rw [(binding x).dispatch real pc sX (decide_eq_true ready.seeLt)]
  exact (decode_eq x s true cfg hb).trans (route.trans hr)

end IsaWitness.Chip.GB10
