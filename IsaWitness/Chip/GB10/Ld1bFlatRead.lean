/- SPDX-License-Identifier: Apache-2.0 -/
module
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

public import IsaWitness.Chip.GB10.Ld1bRegistered
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatRead
import all IsaWitness.Chip.GB10.Ld1bMappedRead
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
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve

private theorem flat_ready {u : State} {acc : AccessDescriptor} {v : BitVec 8}
    (hr : u.regs = (dispatched 1 0).regs) (hm : u.mem = (start 1 0).mem)
    (hq : SveByteReadQ u 1 acc) (byte : u.mem.get? 0x20000 = some v) :
    ReadReadyS u 0 acc ∧ DescDisjoint u := by
  have cfg (va : BitVec 64) : cfgAt u va = cfgAt s1 va :=
    (same_cfg 1 0 hr va).trans (CntbRegistry.same_cfg va)
  have phys : memOf u = memOf s1 := by unfold memOf; rw [hm]; rfl
  have dis : DescDisjoint u := by
    intro x y c pa hc hp a ha i hi
    unfold el0ReadPA? at hp
    rw [cfg,phys] at hp
    rw [phys] at ha
    exact SplitStore.split_disjoint x y c pa ((cfg y).symm.trans hc) hp a ha i hi
  have c0 : cfgAt u 0#64 = some wCfg := (cfg _).trans cfg_eq
  have mo : okResult (translate wCfg (memOf u) readAccess 0#64) = some (0x20000,none) :=
    by rw [phys]; exact mapped
  have hp : el0ReadPA? u 0#64 = some 0x20000 := by
    unfold el0ReadPA?
    rw [c0]
    change (okResult (translate wCfg (memOf u) readAccess 0#64)).bind (fun p => some p.1) = _
    rw [mo]; rfl
  have plan : readPlan u 0#64 1 = some [(0x20000,none)] := by
    have at0 : readAt? u 0#64 true = some (0x20000,none) := by
      unfold readAt?
      rw [c0]
      exact mo
    change (readAt? u 0#64 true).bind (fun p => some [p]) = _
    rw [at0]; rfl
  have b := ram 1 0 hr hm
  have j := inv 1 0 hr []
  obtain ⟨c,sc⟩ := sveByteReadQ_scope b j hq 0#64
  obtain ⟨_, k, hw, hr', hat, hrc, hex, _, _⟩ := hq
  have hk : DataKind acc.acctype := .inr (.inr k)
  refine ⟨⟨c,_,sc,⟨hk,hw,hr',hex,hat,hrc⟩,mem 1 0 hr,plan,?_,?_,
    bigEndian_false_of_execInvW b j _ (dataKind_notNV2 hk),rfl⟩,dis⟩
  · refine ⟨by decide +kernel,by decide +kernel,?_⟩
    intro i _ d hd a ha l hl p pIn
    have ac : accessOf acc true = readAccess := by unfold accessOf; rw [k,hw,hr']; rfl
    rw [ac] at ha
    rw [List.mem_singleton] at pIn
    subst p
    exact dis _ _ _ _ hd hp a ha l hl
  · intro i hi
    obtain rfl : i = 0 := by omega
    change (u.mem.get? 0x20000).isSome = true
    rw [byte]; rfl

/-- A concrete active registered load supplies all side conditions of A27-S. -/
public theorem flat_sat :
    ∃ (u r : State) (acc : AccessDescriptor) (v : BitVec 8),
      ReadReadyS u 0 acc ∧ DescDisjoint u ∧ Mem_read 0#64 1 acc u = .ok v r ∧
      el0ReadByte? u 0 = some v ∧
      (∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? r x = el0ReadByte? u x) ∧
      ∃ t, ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1 0) = .ok () t := by
  obtain ⟨u,acc,data,init,ur,um,_,q,go⟩ := decoded_to_load 1 0 (by decide +kernel)
  obtain ⟨v,r,ok,byte,_,_⟩ := mapped_read ur um q
  obtain ⟨ready,dis⟩ := flat_ready ur um q byte
  obtain ⟨vis,frame⟩ := FlatRead.read_flatS (v := v) (t := r) ready dis ok
  obtain ⟨t,h,_⟩ := one_lane ok data init
  exact ⟨u,r,acc,v,ready,dis,ok,by simpa using vis 0 (by decide),frame,t,
    fun real _ pc => (go real pc).trans h⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
