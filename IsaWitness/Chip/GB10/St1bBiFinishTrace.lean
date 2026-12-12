/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bWalkTrace
public import IsaWitness.Chip.GB10.St1bBiTransferCut
public import IsaWitness.Chip.GB10.St1bBiFinishRun
public import IsaWitness.Chip.GB10.St1bInactiveWalk
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


@[expose] public def St1bBiFault (x : Fields) (vl : Nat) (s z : State) : Prop :=
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
  ∃ (v : State) (seed : AccessDescriptor),
    let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
    (Bytes.store m src (width x) (lanes x vl) addr acc).run v = .error (.User (.Error_ExceptionTaken ())) z ∧
    St1bWalkTrace m src (width x) (lanes x vl) addr acc v z

public theorem st1bBi_finish_trace (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (z : State) (ran : (finish x vl).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    St1bBiFault x vl s z := by
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  have active : Mask.anyActive m (width x) = true := by
    cases h : Mask.anyActive m (width x)
    · obtain ⟨u,a,b,i,ur,cut⟩ := St1bBiRegistry.finish_run vl x s m rfl
      rw [h] at cut
      obtain ⟨t,_,_,_,step⟩ := sve_empty_base x.rn (transfer x m a b i)
        (.peek (Bytes.base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x m a ptr))
        u (by rw [ur]; exact safe)
      have idle : transfer x m a b i = .done := sve_inactive_store m i _ _ a (width_valid x) h
      rw [cut,step,idle] at ran
      cases ran
    · rfl
  obtain ⟨v,seed,vr,vm,ve,cut⟩ := St1bBiRegistry.active_transfer_cut x vl s m rfl active safe
  obtain ⟨vb,vp,vi⟩ := sve_walk_frame ram mem inv (vr.trans hr) (vm.trans hm)
    (Decode.cycleExecReady_sameRegs vr phase)
  have hq := sveByteWriteQ_accSVEV2 v false true (x.rn.toNat != 31) seed
  rw [vr] at hq
  have bad := cut.symm.trans ran
  exact ⟨active,v,seed,vr,vm,ve,bad,st1b_walk_trace _ _ _ _ _ (vr.symm ▸ ha)
    vb vp vi hq (vr.symm ▸ latch) (vr.symm ▸ matched) bad⟩

end IsaWitness.Chip.GB10
