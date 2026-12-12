/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem flat_ready {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt s1 va) (hm : s.mem = s1.mem)
    (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc) :
    WriteReadyS s 4094#64 acc ∧ DescDisjoint s ∧ El0PAInjOn s (fun _ => True) := by
  have phys : memOf s = memOf s1 := by unfold memOf; rw [hm]
  have dis : DescDisjoint s := by
    intro x y c pa hc hp a ha i hi
    unfold el0ReadPA? at hp
    rw [cfg,phys] at hp
    rw [phys] at ha
    exact SplitStore.split_disjoint x y c pa ((cfg y).symm.trans hc) hp a ha i hi
  have inj : El0PAInjOn s (fun _ => True) := by
    intro x _ y pa hx hy
    unfold el0ReadPA? at hx hy
    rw [cfg,phys] at hx hy
    exact SplitStore.split_inj (fun _ => True) x trivial y pa hx hy
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have mo : okResult (translate wCfg (memOf s) wrAccess 4094#64) = some (0x20ffe, none) :=
    by rw [phys]; exact wrMapped
  have plan : writePlan s 4094#64 1 = some [(0x20ffe,none)] := by
    have at0 : writeAt? s 4094#64 true = some (0x20ffe,none) := by
      unfold writeAt?
      rw [c0]
      exact mo
    change (writeAt? s 4094#64 true).bind (fun p => some [p]) = _
    rw [at0]; rfl
  obtain ⟨c, sc⟩ := sveByteWriteQ_scope ram inv hq 4094#64
  obtain ⟨_, k, hw, hr, hat, hrc, hex, _⟩ := hq
  have hk : DataKind acc.acctype := .inr (.inr k)
  refine ⟨⟨c,_,sc,⟨hk,hw,hr,hex,hat,hrc⟩,mem,plan,?_,
    bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 hk),rfl⟩,dis,inj⟩
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  obtain ⟨a, ng, gp, one⟩ := UserView.okResult_some mo
  intro i hi d hd addr ha j hj p hp
  rw [List.mem_singleton] at hp
  subst p
  obtain ⟨h7,h0⟩ := ram.tablesProtected _ _ c0 wrAccess rfl rfl _
    (by rw [one]; exact List.mem_singleton_self _) 0x20ffe a ng gp rfl _ d hd _ addr ha
  change 0x20ffe ≠ addr + j
  unfold pageBase at h7 h0
  omega

end IsaWitness.Chip.GB10.St1bRegistry.One
