/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.SveV1.R

public section
namespace IsaWitness.Std.SveV1
open Cycle
set_option autoImplicit false

theorem select_legacy {w : BitVec 32} {floor : Option Int} {f : Form}
    (h : legacy w floor = some f) : select w floor = some (.legacy f) := by
  rw [select, h]

theorem retry_legacy {w : BitVec 32} {f g : Form}
    (first : classifyForm w = some f) (next : classifyFormAbove f.seeIndex w = some g) :
    select w none = some (.legacy f) ∧ retry w (.legacy f) = some (.legacy g) :=
  ⟨select_legacy first, select_legacy next⟩

theorem select_extra {w : BitVec 32} {floor : Option Int} {k : DeltaKey} :
    select w floor = some (.extra k) ↔
      legacy w floor = none ∧ deltaOrder.find? (active w floor) = some k := by
  cases h : legacy w floor <;> simp [select, h]

end IsaWitness.Std.SveV1
