/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.StoreDoneCutSat
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.TypedWriteTraceV3
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Mem.Store

open IsaWitness.Std.Leak

private theorem read_in_walk {t : State} (post : StorePost start result config.ee 8 0 t)
    {pa n va k tag} (h : Event.memRead pa n va k tag ∈ eventDelta start t) :
    pa ∈ result.reads := by
  have hm : (false, pa, n) ∈ memAccesses (eventDelta start t) :=
    List.mem_filterMap.mpr ⟨_, h, rfl⟩
  have aux : (false, pa, n) ∈ result.reads.map (fun a => (false, a, 8)) := by
    rcases (mapped_frame post).2.2.2 with e | e <;> rw [e, List.mem_append] at hm
    · simpa using hm
    · rcases hm with hm | hm
      · exact hm
      · simp at hm
  obtain ⟨_, ha, e⟩ := List.mem_map.mp aux
  cases e
  exact ha

/-- Decomposition at the final aligned RAM write, before filtering any events. -/
def MappedWriteSteps : Prop :=
  ∀ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t →
    ∃ (u : State) (ad : AddressDescriptor) (ret : PhysMemRetStatus),
      IsaWitness.Std.Leak.EventsPrefix start u ∧ (∀ e ∈ eventDelta start u, WalkEventV3 e) ∧
      ad.vaddress = 0#64 ∧ ad.paddress.address = 0x20000 ∧
      PhysMemWrite ad 8 storeAcc none 0 u = .ok ret t

theorem mapped_write_both [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts]
    (steps : MappedWriteSteps) :
    ∀ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t →
      runBytesV3 start t = runBytes start t ∧
      ∀ b, b ∈ runBytesV3 start t ↔ b ∈ accBytes [(true, 0#64, 8)] := by
  intro t run
  obtain ⟨t', run', post⟩ := mapped_run
  rw [run] at run'
  cases run'
  obtain ⟨u, ad, ret, pref, walkEvents, va, pa, write⟩ := steps t run
  obtain ⟨_, tail, h3, h2⟩ := TypedMem.physMemWrite_nonGic_head_va ad 8 storeAcc none 0
    (.inl rfl) (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel) u t ret write
  have quiet : dataVATraceV3 (eventDelta start u) = [] := by
    apply Sve.quiet walkEvents
    intro e he p n v k tag eq
    subst e
    have h : Event.memRead p n v k tag ∈ eventDelta start t := by
      rw [IsaWitness.Std.Leak.EventsPrefix.eventDelta_append pref tail]
      exact List.mem_append_left _ he
    exact (store_scope.descMem p (read_in_walk post h) 0 (by decide)).2.1
  rw [va] at h3 h2
  obtain ⟨e3, e2⟩ := TypedMem.quiet_before pref tail quiet
  obtain ⟨_, eq, bytes⟩ := TypedMem.single_noSve (e3.trans h3) (e2.trans h2)
  exact ⟨eq,bytes⟩

theorem mapped_write_bytes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts]
    (steps : MappedWriteSteps) : MappedWriteBytes := by
  intro t run
  obtain ⟨eq,bytes⟩ := mapped_write_both steps t run
  rw [← eq]
  exact bytes

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
