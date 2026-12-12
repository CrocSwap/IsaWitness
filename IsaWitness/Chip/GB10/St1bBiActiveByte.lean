/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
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

import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteScope
import all IsaWitness.Std.Base.Memory.Call
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve

/-- The mapped active lane writes one byte. Arbitrary descriptor seeds and
oracle counters are allowed at the byte-walk boundary. -/
public theorem st1bBi_active_byte (u : State) (seed : AccessDescriptor)
    (hr : u.regs = Ld1bRegistry.regsAt 1 4094 2148 (some 0xab) CntbRegistry.start.regs)
    (initial : u.mem = CntbRegistry.start.mem) :
    ∃ z : State, (Forms.Sve.Bytes.store 1#16 0xab#128 8 16
        (Forms.Sve.St1bBi.address 0 16 4094#64)
        (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)).run u = .ok () z ∧
      z.regs = u.regs ∧ u.mem.get? 0x20ffe = some 0#8 ∧
      z.mem = u.mem.insert 0x20ffe 0xab#8 ∧
      EventsPrefix u z ∧ dataVATraceV3 (eventDelta u z) = [(some 4094, 1, true)] := by
  have hm : u.mem = s1.mem := initial
  have cfg (va : BitVec 64) : cfgAt u va = cfgAt s1 va :=
    (Ld1bRegistry.cfg_setup 1 4094 2148 (some 0xab) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 1 4094 2148 (some 0xab) hr hm
  have mem := Ld1bRegistry.mem_setup 1 4094 2148 (some 0xab) hr
  have inv := Ld1bRegistry.inv_setup 1 4094 2148 (some 0xab) hr []
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  obtain ⟨host, wb, _⟩ := sparse_controls cfg hm
  have c0 : cfgAt u 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have phys : memOf u = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨z, ok, put⟩ := first_store (pa := 0x20ffe) ram mem inv hq c0
    (by rw [phys]; exact wrMapped) 0xab#8
  obtain ⟨post, pre, tr⟩ := write_step witFp ha ram mem host wb hq inv ok
  refine ⟨z, ?_, post.2, by rw [hm]; exact zeroBefore, put, pre, tr⟩
  apply (store_completed ..).mpr
  rw [show ((List.range' 0 16).filter fun (i : Nat) => Forms.Sve.Mask.active 1#16 (8 : Nat) i) = [0] by decide]
  exact .cons ok (.nil _)

end IsaWitness.Chip.GB10
