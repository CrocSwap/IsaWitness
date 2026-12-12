/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bFlatPlan
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.SplitStoreInjective
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
import all IsaWitness.Std.Cycle.DataMemory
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

public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatWrite
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteScope
import all IsaWitness.Std.Base.Memory.Call
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.St1bRegistry.One
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve

private theorem one_run {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc) :
    ∃ t : State, (Forms.Sve.Bytes.store 1#16 0xab#128 8 16
        (Forms.Sve.St1bBi.address 0 16 4094#64) acc).run s = .ok () t ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      el0ReadByte? t 4094#64 = some 0xab#8 ∧
      (∀ y : BitVec 64, y.getLsbD 55 = false → y.toNat % 2 ^ 56 ≠ 4094 →
        el0ReadByte? t y = el0ReadByte? s y) ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] := by
  obtain ⟨host, wb, _⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have phys : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨t, ok, put⟩ := first_store (pa := 0x20ffe) ram mem inv hq c0 (by rw [phys]; exact wrMapped) 0xab#8
  obtain ⟨_, pre, tr⟩ := write_step witFp ha ram mem host wb hq inv ok
  obtain ⟨ready, dis, inj⟩ := flat_ready cfg hm ram mem inv hq
  obtain ⟨readback, frame⟩ := FlatWrite.write_flatS (t := t) (w := 0xab#8) ready
    (fun x _ => inj x trivial) dis ok
  refine ⟨t, ?_, by rw [hm]; exact zeroBefore, put, readback 0 (by decide), ?_, pre, tr⟩
  · apply (store_completed ..).mpr
    rw [show ((List.range' 0 16).filter fun (i : Nat) => Forms.Sve.Mask.active 1#16 (8 : Nat) i) = [0] by decide]
    exact .cons ok (.nil _)
  · intro y low ne
    apply frame y low
    intro x hx
    change x ∈ [4094] at hx
    rw [List.mem_singleton.mp hx]
    exact ne

end IsaWitness.Chip.GB10.St1bRegistry.One
