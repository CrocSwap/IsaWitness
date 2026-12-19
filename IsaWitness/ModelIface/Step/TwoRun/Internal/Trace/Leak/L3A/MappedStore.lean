/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedCore

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem start_get (x : Nat) : start.mem.get? x = lookup x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m).get? x =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) from
    (this image ∅).trans (by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
                             rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem start_mem : memOf start = fun a => (lookup a).getD 0 := by
  funext a
  rw [← start_get]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

theorem walk_reads : walk.reads.all (fun a => (List.range 8).all fun i =>
    (lookup (a + i)).isSome && !isMMIO (a + i)) = true := by decide +kernel

theorem walk_ok : walk.alts.all okAt = true := by decide +kernel

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
