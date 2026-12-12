/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- With a fixed byte direction, uniqueness of the list of
virtual addresses gives uniqueness both before and after row projection. -/
public theorem sve_unique_byte_rows {rows : List (Option Nat × Nat × Bool)}
    {ι : Type} {lanes : List ι} {addr : ι → Nat} {wr : Bool}
    (trace : rows = lanes.map (fun i => (some (addr i),1,wr)))
    (unique : (lanes.map addr).Nodup) :
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    ∀ row, rows.count row ≤ 1 := by
  have projected : (rows.map Prod.fst).Nodup := by
    rw [trace,List.map_map]
    exact List.pairwise_map.mpr ((List.pairwise_map.mp unique).imp
      (fun ne eq => ne (Option.some.inj eq)))
  have nodup : rows.Nodup :=
    (List.pairwise_map.mp projected).imp (fun ne eq => ne (congrArg Prod.fst eq))
  exact ⟨nodup,projected,fun va => List.nodup_iff_count.mp projected _,List.nodup_iff_count.mp nodup⟩

end IsaWitness.Chip.GB10
