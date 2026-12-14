/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.SveV1.R
import IsaWitness.Cycle.Proof.S3V2.SeeRetryAboveCert

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Cycle.Proof.S3V2.SeeAboveCert
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

private theorem legacyCertificate :
    allForms.all (fun f =>
      deltaOrder.all (fun k => disjointCube k.desc.mask k.desc.value f.mask f.value)) = true := by
  decide +kernel

private theorem deltaCertificate :
    deltaOrder.all (fun k => deltaOrder.all (fun j =>
      decide (k = j) || disjointCube k.desc.mask k.desc.value j.desc.mask j.desc.value)) =
      true := by
  decide +kernel

theorem deltaMem (k : DeltaKey) : k ∈ deltaOrder := by cases k <;> decide

theorem legacyApart {k : DeltaKey} {w : BitVec 32}
    (hit : w &&& k.desc.mask = k.desc.value) (f : Form) (mem : f ∈ allForms) :
    (w &&& f.mask == f.value) = false :=
  and_ne_of_disjoint hit
    (List.all_eq_true.mp (List.all_eq_true.mp legacyCertificate f mem) k (deltaMem k))

theorem hitUnique {k j : DeltaKey} {w : BitVec 32}
    (hit : w &&& k.desc.mask = k.desc.value)
    (other : w &&& j.desc.mask = j.desc.value) : k = j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp deltaCertificate k (deltaMem k)) j (deltaMem j)
  rcases Bool.or_eq_true _ _ |>.mp h with eq | apart
  · exact of_decide_eq_true eq
  · have bad := and_ne_of_disjoint hit apart
    simp [other] at bad

theorem legacyMiss {k : DeltaKey} {w : BitVec 32}
    (hit : w &&& k.desc.mask = k.desc.value) (floor : Option Int) : legacy w floor = none := by
  cases floor <;> apply List.find?_eq_none.mpr <;> intro f mem <;>
    simp [matchesForm, legacyApart hit f mem]

theorem activeHit {k : DeltaKey} {floor : Option Int} {w : BitVec 32}
    (h : active w floor k = true) :
    w &&& k.desc.mask = k.desc.value ∧ floor.getD (-1) < k.desc.see := by
  simpa [active] using h

theorem firstActive {k : DeltaKey} {floor : Option Int} {w : BitVec 32}
    (h : active w floor k = true) : deltaOrder.find? (active w floor) = some k := by
  cases e : deltaOrder.find? (active w floor) with
  | none => exact False.elim (List.find?_eq_none.mp e k (deltaMem k) h)
  | some j => exact congrArg some (hitUnique (activeHit (List.find?_some e)).1 (activeHit h).1)

end IsaWitness.Std.SveV1
