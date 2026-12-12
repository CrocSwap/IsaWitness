/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

public import IsaWitness.Chip.GB10.Ld1bOneLane
public import IsaWitness.Chip.GB10.Ld1bMappedRead
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Ld1bBi

private theorem write_phase {vl : Nat} (s : State) (phase : CycleExecReady s) (dst : Fin 32)
    (v : BitVec vl) :
    ∃ t, (Write.writeZ dst v).run s = .ok () t ∧
      t.mem = s.mem ∧ t.events = s.events ∧ CycleExecReady t := by
  have store (ks : List Nat) :
      ∃ t, (SimdReg.store dst (fun _ => v) vl).run (BtiStep.bumpsState ks s) = .ok () t ∧
        t.mem = s.mem ∧ t.events = s.events ∧ CycleExecReady t := by
    let q := BtiStep.bumpsState ks s
    have ph : CycleExecReady q := Decode.cycleExecReady_sameRegs (BtiStep.bumpsState_regs ks s) phase
    have h := bumps_mem ks s
    have ret : ∃ t u, (SimdReg.store dst (fun _ => v) vl).run q = .ok () t ∧
        t.mem = q.mem ∧ t.events = q.events ∧ t.regs = SimdReg.updateZ dst u q.regs := by
      obtain ⟨z, took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
      simp only [SimdReg.store, SimdReg.storeWith, Prog.run_choose, took]
      exact ⟨_,_,rfl,rfl,rfl,rfl⟩
    obtain ⟨t,u,ok,hm,he,hr⟩ := ret
    exact ⟨t,ok,hm.trans h.1,he.trans h.2,Decode.cycleExecReady_sameRegs hr (cycleExecReady_updateZ q ph dst u)⟩
  simp only [Write.writeZ, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run] <;> exact store _

public theorem one_lane_phase {u : State} {acc : AccessDescriptor}
    (hr : u.regs = (dispatched 1 0).regs) (hm : u.mem = (start 1 0).mem)
    (hq : SveByteReadQ u 1 acc) (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 1#16 0 16 (address 0 16 0) acc data init).run u = .ok () t ∧ CycleExecReady t := by
  obtain ⟨v,r,ok,_⟩ := mapped_read hr hm hq
  have hi := inv 1 0 hr []
  have pre := memReadPremiseV2_of_sveByteReadQ (va := 0#64) (ram 1 0 hr hm) (mem 1 0 hr) hi hq
  have good := memRead_runOK2_of_premiseV2 witFp hi.1.1.1.1.user.aarch64 hi pre
  rw [ok] at good
  have phase : CycleExecReady r := ((runOK2_ok _ _).mp good).1.1.1
  obtain ⟨t,h,_,wr,_⟩ := one_lane ok data init
  obtain ⟨z,w,_,_,hp⟩ := write_phase r phase 0 ((List.range' 1 15).foldl
    (fun a i => Fill.put i 0#8 a) (Fill.put 0 v init))
  rw [wr] at w
  cases w
  exact ⟨t,h,hp⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
