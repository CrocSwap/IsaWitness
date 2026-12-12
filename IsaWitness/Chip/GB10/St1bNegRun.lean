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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.St1bRegistry.Negative
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve

private theorem wrMappedZero : okResult (translate wCfg (memOf (st false)) wrAccess 0#64) =
    some (0x20000, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) wrAccess 0#64) with
    | some (pa, none) => pa == 0x20000 | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) wrAccess 0#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20000) = true at h
      rw [beq_iff_eq.mp h]

private theorem oldByte : (st false).mem.get? 0x20000 = some 0#8 := by
  change (memOfList (descs false)).get? _ = _
  rw [get?_memOfList]
  decide +kernel

private theorem one_run {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc) :
    ∃ t : State, (Forms.Sve.Bytes.store 1#16 0xab#128 8 16
        (Forms.Sve.St1bBi.address (-1) 16 16#64) acc).run s = .ok () t ∧
      s.mem.get? 0x20000 = some 0#8 ∧ t.mem = s.mem.insert 0x20000 0xab#8 ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 0, 1, true)] := by
  obtain ⟨host, wb, _⟩ := sparse_controls cfg hm
  have c0 : cfgAt s 0#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 0#64 0#64 (by decide)).trans cfg_eq)
  have phys : memOf s = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨t, ok, put⟩ := first_store (pa := 0x20000) ram mem inv hq c0 (by rw [phys]; exact wrMappedZero) 0xab#8
  obtain ⟨_, pre, tr⟩ := write_step witFp ha ram mem host wb hq inv ok
  refine ⟨t, ?_, by rw [hm]; exact oldByte, put, pre, tr⟩
  · apply (store_completed ..).mpr
    rw [show ((List.range' 0 16).filter fun (i : Nat) => Forms.Sve.Mask.active 1#16 (8 : Nat) i) = [0] by decide]
    exact .cons ok (.nil _)

end IsaWitness.Chip.GB10.St1bRegistry.Negative
