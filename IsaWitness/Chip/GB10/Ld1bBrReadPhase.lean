/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrTransferWitness
import IsaWitness.Chip.GB10.SveEmptyMask
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
import all IsaWitness.Chip.GB10.Ld1bBrLane
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak.Sve
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

public theorem read_phase (b : BitVec 64) (u : State)
    (hr : u.regs = Register.SEE.set ld1bBr.seeIndex (start 1 b).regs)
    (hm : u.mem = (start 1 b).mem) (va : BitVec 64) (acc : AccessDescriptor)
    (hq : SveByteReadQ u 1 acc) :
    RunOK2 (ExecInvW [] u) (ExecW u) (ExcTakenDone [] u) (Mem_read va 1 acc u) := by
  have ram := Ld1bRegistry.ram_setup 1 b 1899 (some 123) hr hm
  have mem := Ld1bRegistry.mem_setup 1 b 1899 (some 123) hr
  have inv := Ld1bRegistry.inv_setup 1 b 1899 (some 123) hr []
  exact memRead_runOK2_of_premiseV2 witFp (by rw [hr]; exact (ready 1 b).aarch64) inv
    (memReadPremiseV2_of_sveByteReadQ ram mem inv hq)

public theorem single_phase (addr : Int → BitVec 64) (a : addr 0 = 0#64)
    {u r : State} {v : BitVec 8} {acc : AccessDescriptor}
    (ok : Mem_read 0#64 1 acc u = .ok v r) (live : CycleExecReady r)
    (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 1#16 0 16 addr acc data init).run u = .ok () t ∧ CycleExecReady t := by
  rw [load,walk,loadStep,ite_eq_left (by decide +kernel)]
  have z : addr (↑(0 : Nat)) = 0#64 := a
  simp only [Prog.run_call,Call.run,Mem.Call.run,z,ok,Nat.zero_add]
  rw [idle addr 15 1 acc _ (by decide +kernel)]
  change ∃ t, (Write.writeZ 0 ((List.range' 1 15).foldl (fun r i => Fill.put i 0#8 r)
    (Fill.put 0 v init))).run r = .ok () t ∧ CycleExecReady t
  rw [byte_fill]
  obtain ⟨t,ran,_,_,ph⟩ := Ld1bRegistry.empty_phase_vl r live 0 addr acc data
    (v.zeroExtend 128) (0#0) (fun i => sve_active_zero _ _ i)
  exact ⟨t,ran,ph⟩

end IsaWitness.Chip.GB10.Ld1bBrRegistry
