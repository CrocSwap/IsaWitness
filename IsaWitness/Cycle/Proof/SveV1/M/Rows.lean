/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.SveV1.M.Fold

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open Cycle UserView Exception.SvcDecode
set_option autoImplicit false

variable {trace : VATrace} {s t : State} {w : BitVec 32} {real : Type} [SailReal real]
  {k : DeltaKey} {p : BytePlan} {store : Bool} {ids : List Nat}

/-- Use the exact suffix projected by Leak.eventDelta in the Step consumer. -/
theorem suffixOfAppend {δ} (eq : t.events.toList = s.events.toList ++ δ) :
    (t.events.extract s.events.size t.events.size).toList = δ := by
  rw [Array.toList_extract, eq]
  have sz : t.events.size = (s.events.toList ++ δ).length := by
    rw [← Array.length_toList, eq]
  rw [sz, ← Array.length_toList, List.extract_eq_take_drop, List.drop_left,
    List.length_append, Nat.add_sub_cancel_left, List.take_length]

theorem Observed.rowCount (o : Observed trace s t p store ids) :
    (trace (t.events.extract s.events.size t.events.size).toList).length = ids.length := by
  obtain ⟨δ, eq, rows⟩ := o
  rw [suffixOfAppend eq, rows, BytePlan.rows, List.length_map]

theorem TransferFault.count (o : TransferFault trace s t p store) (vl : p.vlBits = 128) :
    (trace (t.events.extract s.events.size t.events.size).toList).length < 16 ∧
      (1 < p.stride →
        (trace (t.events.extract s.events.size t.events.size).toList).length < 8) := by
  obtain ⟨δ, eq, bound⟩ := o.strict vl
  rw [suffixOfAppend eq]
  exact bound

theorem transferRows (start : TransferStart k s w) (vl : p.vlBits =
    (SimdLength.lengthAt s.regs).toNat)
    (obs : Observed trace s t p store p.lanes ∨ TransferFault trace s t p store) :
    ∃ js, (∃ tail, p.lanes = js ++ tail) ∧ js.length ≤ 16 ∧
      trace (t.events.extract s.events.size t.events.size).toList = p.rows store js := by
  have h := (p.laneBound (vl.trans (congrArg Int.toNat (matchedLength start.matched)))).1
  rcases obs with ⟨δ, eq, rows⟩ | ⟨δ, eq, rows⟩ | ⟨js, i, tail, lanes, δ, eq, rows⟩
  · exact ⟨p.lanes, ⟨[], (List.append_nil _).symm⟩, h, by rw [suffixOfAppend eq, rows]⟩
  · exact ⟨[], ⟨p.lanes, rfl⟩, Nat.zero_le _, by rw [suffixOfAppend eq, rows]⟩
  · rw [lanes, List.length_append] at h
    exact ⟨js, ⟨i :: tail, lanes⟩, by omega, by rw [suffixOfAppend eq, rows]⟩

end IsaWitness.Std.SveV1
