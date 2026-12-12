module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatStoreRanges
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutWrites
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

theorem storeRanges_length (start : Nat) (ns : List Nat) :
    (flatAccessBytes (storeRanges start ns)).length = ns.sum := by
  induction ns generalizing start with
  | nil => rfl
  | cons n ns ih =>
    rw [storeRanges, List.sum_cons]
    change (((List.range n).map fun j => (true, BitVec.ofNat 64 start + BitVec.ofNat 64 j)) ++ flatAccessBytes (storeRanges (start + n) ns)).length = _
    rw [List.length_append, ih, List.length_map, List.length_range]

/-- Arbitrary chunk widths, including zeros. The address wraps exactly as in the flat trace. -/
theorem storeRanges_index (start : Nat) (ns : List Nat) (i : Nat) (hi : i < ns.sum) :
    (flatAccessBytes (storeRanges start ns))[i]? = some (true, BitVec.ofNat 64 (start + i)) := by
  induction ns generalizing start i with
  | nil => simp at hi
  | cons n ns ih =>
    rw [List.sum_cons] at hi
    rw [storeRanges]
    change (((List.range n).map fun j => (true, BitVec.ofNat 64 start + BitVec.ofNat 64 j)) ++
      flatAccessBytes (storeRanges (start + n) ns))[i]? = _
    by_cases h : i < n
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_eq_getElem (by simpa using h),
        List.getElem_map, List.getElem_range, BitVec.ofNat_add]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map, List.length_range,
        ih (start + n) (i - n) (by omega), show start + n + (i - n) = start + i by omega]

end
end IsaWitness.Std.Leak
