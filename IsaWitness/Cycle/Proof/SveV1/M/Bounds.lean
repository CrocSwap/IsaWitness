/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.M

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open SimdLength SimdAccess
set_option autoImplicit false

/-- Both GB10 core types implement 128-bit SVE and neither supports streaming. -/
theorem matchedLength {r : Regs} (matched : MatchesChipFull gb10 r) : lengthAt r = 128 := by
  obtain ⟨i, m, v⟩ := matched
  have off := m.2.2 .FEAT_SME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have fa := m.2.2 .FEAT_SME_FA64 false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have mx := v.1 128 (by
    change (core i).microarchitecture.maxSveVectorBits = _
    unfold core
    split <;> rfl)
  change Register.__max_implemented_sveveclen.get r = (128 : Int) at mx
  have norm : streaming r = false := by rw [streaming, off]; rfl
  unfold lengthAt lengthAtMode
  rw [norm, maximumNonStreamingVectorLength, fa, mx]
  simp only [Bool.false_eq_true, ↓reduceIte, roundedLength]
  repeat' first | split | omega

theorem BytePlan.laneBound (p : BytePlan) (vl : p.vlBits = 128) :
    p.lanes.length ≤ 16 ∧ (1 < p.stride → p.lanes.length ≤ 8) := by
  have h : p.lanes.length ≤ 128 / (8 * p.stride) := by
    unfold lanes
    simpa only [List.length_range, vl] using
      List.length_filter_le (fun i => p.pred.getLsbD (p.stride * i))
        (List.range (p.vlBits / (8 * p.stride)))
  have pos : 0 < p.stride := Nat.pow_pos (by decide)
  constructor
  · exact Nat.le_trans h (Nat.div_le_div_left (by omega : 8 ≤ 8 * p.stride) (by decide))
  · intro wide
    exact Nat.le_trans h (Nat.div_le_div_left (by omega : 16 ≤ 8 * p.stride) (by decide))

end IsaWitness.Std.SveV1
