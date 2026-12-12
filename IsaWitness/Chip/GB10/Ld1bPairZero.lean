/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bPairRead
import all IsaWitness.Chip.GB10.Ld1bMappedRead
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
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
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve

private theorem mapped2 : okResult (translate wCfg (memOf (st false)) readAccess 2#64) =
    some (0x20002, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) readAccess 2#64) with
    | some (pa, none) => pa == 0x20002 | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) readAccess 2#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20002) = true at h
      rw [beq_iff_eq.mp h]


public theorem pair_read_zero (m b see z) {u : State} {acc : AccessDescriptor}
    (hr : u.regs = regsAt m b see z CntbRegistry.start.regs) (hm : u.mem = CntbRegistry.start.mem)
    (hq : SveByteReadQ u 1 acc) :
    ∃ r t, Mem_read 0#64 1 acc u = .ok 0#8 r ∧ Mem_read 2#64 1 acc r = .ok 0#8 t ∧
      EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [(some 0,1,false),(some 2,1,false)] := by
  obtain ⟨v,r,a,rm,rr,hv,p1,t1⟩ := read_at m b see z hr hm hq 0 0x20000 (by decide) mapped
  have q := read_fixed (inv_setup m b see z hr []) hq r
  obtain ⟨w,t,c,_,_,hw,p2,t2⟩ := read_at m b see z (rr.trans hr) (rm.trans hm) q 2 0x20002 (by decide) mapped2
  rw [hm] at hv
  rw [rm,hm] at hw
  have bytes : (st false).mem.get? 0x20000 = some 0#8 ∧ (st false).mem.get? 0x20002 = some 0#8 := by
    rw [get?_st,get?_st]
    decide +kernel
  rw [Option.some.inj (hv.symm.trans bytes.1)] at a
  rw [Option.some.inj (hw.symm.trans bytes.2)] at c
  refine ⟨r,t,a,c,p1.trans p2,?_⟩
  rw [p1.eventDelta_append p2,dataVATraceV3_append,t1,t2]
  rfl

end IsaWitness.Chip.GB10.Ld1bRegistry
