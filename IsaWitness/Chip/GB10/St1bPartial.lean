/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
public import IsaWitness.Chip.GB10.St1bByteMemory
public import IsaWitness.Chip.GB10.SveEndMemory
import all IsaWitness.Chip.GB10.St1bCompletedPost
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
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


open IsaWitness.Std.Leak.Sve IsaWitness.Chip

/-- The ordered active prefix executes before the failing lane. Only the
faulting translation update separates the prefix memory from cycle exit. -/
@[expose] public def St1bPartial (x : Fields) (vl : Nat) (s z final : State) : Prop :=
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
  ∃ (v : State) (seed : AccessDescriptor),
    let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
    (Bytes.store m src (width x) (lanes x vl) addr acc).run v = .error (.User (.Error_ExceptionTaken ())) z ∧
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
      ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) = done ++ i :: rest ∧
      Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte src (width x) j)) done v u ∧
      Mem_set (addr i) 1 acc (lowByte src (width x) i) u = .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace (addr i) acc v.regs z ∧ St1bFaultMemory (addr i) acc u final

public theorem st1b_partial {x : Fields} {vl : Nat} {s z final s0 : State} {see : Int}
    (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (mt : MatchesChipFull gb10 s0.regs) (hr : s.regs = Register.SEE.set see s0.regs)
    (hm : s.mem = s0.mem) (phase : CycleExecReady s)
    (fault : St1bBiFault x vl s z) (ep : CycleEpilogueReady z) (endRun : userEnd z = .ok () final) :
    St1bPartial x vl s z final := by
  obtain ⟨active,v,seed,vr,vm,ve,storeRun,done,i,rest,u,cut,completed,ur,ui,bad,trace⟩ := fault
  obtain ⟨vb,vp,vi⟩ := sve_walk_frame ram mem inv (vr.trans hr) (vm.trans hm)
    (Decode.cycleExecReady_sameRegs vr phase)
  have hq := sveByteWriteQ_accSVEV2 v false true (x.rn.toNat != 31) seed
  rw [vr] at hq
  have regs := ur.trans (vr.trans hr)
  have latch : ThisInstrA64 u.regs := by
    rw [regs]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 inv.1.1.2.1.2)
  obtain ⟨_,effect⟩ := st1b_byte_memory vb vp ui (write_fixed vi hq u) latch (by rw [regs]; exact mt) bad
  refine ⟨active,v,seed,vr,vm,ve,storeRun,done,i,rest,u,cut,completed,bad,trace,?_⟩
  obtain ⟨m,t⟩ := sve_end_memory ep endRun
  unfold St1bFaultMemory
  rw [m,t]
  exact effect

end IsaWitness.Chip.GB10
