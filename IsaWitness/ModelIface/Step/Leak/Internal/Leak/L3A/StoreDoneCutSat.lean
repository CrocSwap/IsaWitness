/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.MappedRead
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CallLogs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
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

/-- The typed VA trace obligation for this concrete successful call. -/
def MappedWriteBytes : Prop :=
  ∀ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t →
    ∀ b, b ∈ runBytes start t ↔ b ∈ accBytes [(true, 0#64, 8)]

theorem mapped_store_done [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts]
    [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    (typed : MappedWriteBytes) :
    ∃ t : State,
      (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t ∧
      MemDoneCut start t [(true, 0#64, 8)] (byteWrites 0#64 (0#64) 8) := by
  obtain ⟨t, run, post⟩ := mapped_run
  obtain ⟨hr, hm, pref, _⟩ := mapped_frame post
  refine ⟨t, run, pref, Nat.le_refl _, ?_, by decide, ?_⟩
  · rw [List.take_length]
    exact typed t run
  intro q _ b hb
  have same : memOf t = memOf start := by unfold memOf; rw [hm]
  have h : el0ReadByte? start q = some b := by
    unfold el0ReadByte? at *
    rw [ft.cfgAt_regs_only start t q hr, same, hm] at hb
    exact hb
  unfold lastWrite
  cases e : (byteWrites 0#64 (0#64) 8).reverse.find? (fun w => w.1 == q) with
  | none => exact h
  | some w =>
    have hp := List.find?_some e
    have he : w.1 = q := beq_iff_eq.mp hp
    have hw := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    simp only [BitVec.zero_add] at he
    rw [← he] at h
    simpa using read_zero (List.mem_range.mp hi) h

theorem store_done_cut_sat [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts]
    [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    (typed : MappedWriteBytes) :
    ∃ (s t : State) (acc : AccessDescriptor),
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      MemDoneCut s t [(true, 0#64, 8)] (byteWrites 0#64 (0#64) 8) := by
  obtain ⟨t,run,cut⟩ := mapped_store_done typed
  exact ⟨start,t,storeAcc,run,cut⟩

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
