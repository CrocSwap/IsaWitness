/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem mapped1 : okResult (translate wCfg (memOf (st false)) readAccess 1#64) =
    some (0x20001, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) readAccess 1#64) with
    | some (pa, none) => pa == 0x20001 | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) readAccess 1#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20001) = true at h
      rw [beq_iff_eq.mp h]

private theorem mapped3 : okResult (translate wCfg (memOf (st false)) readAccess 3#64) =
    some (0x20003, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) readAccess 3#64) with
    | some (pa, none) => pa == 0x20003 | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) readAccess 3#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20003) = true at h
      rw [beq_iff_eq.mp h]


private theorem read_at (m b see z) {u : State} {acc : AccessDescriptor}
    (hr : u.regs = regsAt m b see z CntbRegistry.start.regs) (hm : u.mem = CntbRegistry.start.mem)
    (hq : SveByteReadQ u 1 acc) (va : BitVec 64) (pa : Nat) (low : va.getLsbD 55 = false)
    (mappedAt : okResult (translate wCfg (memOf s1) readAccess va) = some (pa, none)) :
    ∃ (v : BitVec 8) (t : State), Mem_read va 1 acc u = .ok v t ∧
      t.mem = u.mem ∧ t.regs = u.regs ∧ u.mem.get? pa = some v ∧ EventsPrefix u t ∧
      dataVATraceV3 (eventDelta u t) = [(some va.toNat,1,false)] := by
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
  have cv : cfgAt u va = some wCfg := (cfg _).trans
    ((UserView.cfgAt_sameVARange s1 va 0#64 low).trans cfg_eq)
  obtain ⟨v,t,ok,tm,trg,byte⟩ := sve_first_byte hB hM hi hq cv (pa := pa) (by rw [phys]; exact mappedAt)
  obtain ⟨_,pre,tr⟩ := read_step witFp hi.1.1.1.1.user.aarch64 hB hM host wb hq hi ok
  exact ⟨v,t,ok,tm,trg,byte,pre,tr⟩

private theorem pair_read (m b see z) {u : State} {acc : AccessDescriptor}
    (hr : u.regs = regsAt m b see z CntbRegistry.start.regs) (hm : u.mem = CntbRegistry.start.mem)
    (hq : SveByteReadQ u 1 acc) :
    ∃ r t, Mem_read 1#64 1 acc u = .ok 0#8 r ∧ Mem_read 3#64 1 acc r = .ok 0x91#8 t ∧
      EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [(some 1,1,false),(some 3,1,false)] := by
  obtain ⟨v,r,a,rm,rr,hv,p1,t1⟩ := read_at m b see z hr hm hq 1 0x20001 (by decide) mapped1
  have q := read_fixed (inv_setup m b see z hr []) hq r
  obtain ⟨w,t,c,_,_,hw,p2,t2⟩ := read_at m b see z (rr.trans hr) (rm.trans hm) q 3 0x20003 (by decide) mapped3
  rw [hm] at hv
  rw [rm,hm] at hw
  have bytes : (st false).mem.get? 0x20001 = some 0#8 ∧ (st false).mem.get? 0x20003 = some 0x91#8 := by
    rw [get?_st,get?_st]
    decide +kernel
  rw [Option.some.inj (hv.symm.trans bytes.1)] at a
  rw [Option.some.inj (hw.symm.trans bytes.2)] at c
  refine ⟨r,t,a,c,p1.trans p2,?_⟩
  rw [p1.eventDelta_append p2,dataVATraceV3_append,t1,t2]
  rfl

end IsaWitness.Chip.GB10.Ld1bRegistry
