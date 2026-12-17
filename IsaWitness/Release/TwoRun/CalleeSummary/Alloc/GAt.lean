/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trajectory
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
set_option autoImplicit false

namespace Ent
variable (e : Ent)

theorem g0_29 : (e.gAt 0)[29] = e.g0[29] := by
  rfl

theorem g0_30 : (e.gAt 0)[30] = e.g0[30] := by
  rfl

theorem g1_19 : (e.gAt 1)[19] = e.g0[19] := by
  rfl

theorem g4_0 : (e.gAt 4)[0] = e.g0[0] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g5_0 : (e.gAt 5)[0] = e.g0[0] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g6_8 : (e.gAt 6)[8] = e.tls := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g7_1 : (e.gAt 7)[1] = e.size := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g8_8 : (e.gAt 8)[8] = e.tls := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g9_9 : (e.gAt 9)[9] = (e.size + 7#64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g10_10 : (e.gAt 10)[10] = (e.tls + 32#64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g11_8 : (e.gAt 11)[8] = e.heap := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g11_9 : (e.gAt 11)[9] = e.rounded := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g12_11 : (e.gAt 12)[11] = e.counter := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g13_9 : (e.gAt 13)[9] = (e.heap + e.rounded) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g14_10 : (e.gAt 14)[10] = (e.tls + 32#64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g14_11 : (e.gAt 14)[11] = (e.counter + 1#64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g15_9 : (e.gAt 15)[9] = e.pg := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g16_0 : (e.gAt 16)[0] = e.base := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g17_0 : (e.gAt 17)[0] = e.base := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g18_9 : (e.gAt 18)[9] = e.pg := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g19_0 : (e.gAt 19)[0] = e.base := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_9 : (e.gAt 20)[9] = e.pg := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_8 : (e.gAt 20)[8] = e.next := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g21_10 : (e.gAt 21)[10] = (e.used.setWidth 64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g22_9 : (e.gAt 22)[9] = e.pg := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g22_8 : (e.gAt 22)[8] = ((e.used + 1#32).setWidth 64) := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_0 : (e.gAt 23)[0] = e.base := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g23_19 : (e.gAt 23)[19] = e.size := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g26_30 : (e.gAt 26)[30] = e.g0[30] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g27_0 : (e.gAt 27)[0] = e.base := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g27_hi (i : Nat) (h1 : 19 ≤ i) (h2 : i < 31) : (e.gAt 27)[i] = e.g0[i] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds]
  rcases (by omega : i = 19 ∨ (20 ≤ i ∧ i ≤ 28) ∨ i = 29 ∨ i = 30) with rfl | h | rfl | rfl
  · simp
  · have h30 : 30 ≠ i := by omega
    have h29 : 29 ≠ i := by omega
    have h19 : 19 ≠ i := by omega
    have h11 : 11 ≠ i := by omega
    have h10 : 10 ≠ i := by omega
    have h9 : 9 ≠ i := by omega
    have h8 : 8 ≠ i := by omega
    have h1 : 1 ≠ i := by omega
    have h0 : 0 ≠ i := by omega
    simp_all
  · simp
  · simp

end Ent

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
