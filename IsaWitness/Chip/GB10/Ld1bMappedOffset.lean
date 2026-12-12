/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bMappedRead
import all IsaWitness.Chip.GB10.Ld1bMappedRead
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

public theorem mapped_offset (m b see z) {u : State} {acc : AccessDescriptor}
    (hr : u.regs = regsAt m b see z CntbRegistry.start.regs) (hm : u.mem = CntbRegistry.start.mem)
    (hq : SveByteReadQ u 1 acc) :
    ∃ (v : BitVec 8) (t : State), Mem_read 0#64 1 acc u = .ok v t ∧
      u.mem.get? 0x20000 = some v ∧ EventsPrefix u t ∧
      dataVATraceV3 (eventDelta u t) = [(some 0,1,false)] := by
  have cfg (va : BitVec 64) : cfgAt u va = cfgAt s1 va :=
    (cfg_setup m b see z hr va).trans (CntbRegistry.same_cfg va)
  have phys : memOf u = memOf s1 := by unfold memOf; rw [hm]; rfl
  have c0 : cfgAt u 0#64 = some wCfg := (cfg _).trans cfg_eq
  have host := (Translate.Proof.cfgAt_facts c0).choose_spec.regime.trans
    ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  have wb : WBMap u := by
    intro va c hc ac hf ha alt hmem pa attrs ng gp ho
    rw [phys] at hmem
    exact mappedWB va c ((cfg va).symm.trans hc) ac hf ha alt hmem pa attrs ng gp ho
  have hB := ram_setup m b see z hr hm
  have hM := mem_setup m b see z hr
  have hi := inv_setup m b see z hr []
  obtain ⟨v,t,ok,_,_,byte⟩ := sve_first_byte hB hM hi hq c0 (pa := 0x20000) (by rw [phys]; exact mapped)
  obtain ⟨_,pre,tr⟩ := read_step witFp hi.1.1.1.1.user.aarch64 hB hM host wb hq hi ok
  exact ⟨v,t,ok,byte,pre,tr⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
