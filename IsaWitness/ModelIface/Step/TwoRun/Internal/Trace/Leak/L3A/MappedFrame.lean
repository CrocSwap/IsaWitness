/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedRun
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Mem.Store

private theorem zero_data : (List.range 8).all (fun i => lookup (0x20000 + i) == some 0) = true :=
  by decide +kernel

private theorem unchanged :
    storeBytes (n := 8) start.mem 0x20000 0 = start.mem := by
  have keep : ∀ l : List (Fin 8),
      (l.map fun i => (0x20000 + i.val, (0#64).extractLsb' (8 * i.val) 8)).foldl
        (fun m p => m.insert p.1 p.2) start.mem = start.mem := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := beq_iff_eq.mp (List.all_eq_true.mp zero_data i.val (List.mem_range.mpr i.isLt))
      have e : start.mem.insert (0x20000 + i.val) ((0#64).extractLsb' (8 * i.val) 8) =
          start.mem := by
        apply Std.ExtHashMap.ext_getElem?
        intro a
        rw [Std.ExtHashMap.getElem?_insert]
        split
        · rename_i ha
          rw [← beq_iff_eq.mp ha, ← Std.ExtHashMap.get?_eq_getElem?, start_get, hi]
          simp
        · rfl
      simp only [List.map_cons, List.foldl_cons, e]
      exact ih
  exact keep [0,1,2,3,4,5,6,7]

theorem mapped_frame {t : State} (post : StorePost start result config.ee 8 0 t) :
    t.regs = start.regs ∧ t.mem = start.mem ∧
    (∃ δ, t.events.toList = start.events.toList ++ δ) ∧
    (memAccesses (IsaWitness.Std.Leak.eventDelta start t) =
      result.reads.map (fun a => (false, a, 8)) ++ [(true, 0x20000, 8)] ∨
     memAccesses (IsaWitness.Std.Leak.eventDelta start t) =
      result.reads.map (fun a => (false, a, 8)) ++
        List.ofFn (fun i : Fin 8 => (true, 0x20000 + i.val, 1))) := by
  obtain ⟨alt, ha, pa, a, g, p, ok, hr, hm, ev, pref, _⟩ := post
  obtain ⟨⟨_, _, _, out⟩, hu⟩ := store_ok ha
  rw [out] at ok
  cases ok
  rw [hu] at hm ev
  refine ⟨hr, hm.trans unchanged, ⟨t.events.toList.drop start.events.size, ?_⟩, ?_⟩
  · exact (List.take_append_drop start.events.size t.events.toList).symm.trans
      (congrArg (· ++ _) pref)
  · have delta : IsaWitness.Std.Leak.eventDelta start t =
        t.events.toList.drop start.events.size := by
      simp only [IsaWitness.Std.Leak.eventDelta, Array.toList_extract]
      rw [show t.events.size = t.events.toList.length from Array.length_toList.symm]
      rw [List.extract, ← List.length_drop, List.take_length]
    rw [delta]
    simpa only [accessesOf, List.append_nil] using ev

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
