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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Cntb
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10
open Cycle Cycle.Proof UserView RegistryV2.Sve SveFetchExample
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

public theorem sve_site_gates {w : BitVec 32} {s0 sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s0 c acc) (reach : ReachExec s0 sF sX drawn w)
    (init : s0.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 }) :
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
