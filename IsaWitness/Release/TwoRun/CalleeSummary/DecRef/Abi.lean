/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Run
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Reading
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Abi`: the return frames (D2309 C3)

`g46_hi`: at the return the callee-saved `X19`-`X30` are the entry's (`X25`-`X28` never
written, the rest restored by the epilogue's `ldp`s); `abiFrame`, `sysFrame`, `memFrame` (as
    `Alloc.Abi`).
-/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- No trace step writes `X25`-`X28`. -/
theorem stepG_keep (k : Nat) (hk : k < 46) (g : Vector (BitVec 64) 31) (i : Nat) (h1 : 25 ≤ i)
    (h2 : i ≤ 28) (hi : i < 31) : (e.stepG k g)[i] = g[i] :=
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => by
    show (g.setIfInBounds 29 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 5, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => by
    show (g.setIfInBounds 19 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 9, _ => by
    show (g.setIfInBounds 21 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 10, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 11, _ => by
    show (g.setIfInBounds 9 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 15, _ => by
    show (g.setIfInBounds 22 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 16, _ => rfl
  | 17, _ => by
    show (g.setIfInBounds 30 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 18, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 19, _ => by
    show (g.setIfInBounds 9 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 20, _ => by
    show (g.setIfInBounds 10 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 21, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 22, _ => by
    show (g.setIfInBounds 1 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 23, _ => by
    show (g.setIfInBounds 9 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 24, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 25, _ => by
    show (g.setIfInBounds 0 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 26, _ => rfl
  | 27, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 28, _ => by
    show (g.setIfInBounds 9 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 32, _ => by
    show (g.setIfInBounds 9 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 33, _ => rfl
  | 34, _ => rfl
  | 35, _ => by
    show (g.setIfInBounds 8 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 36, _ => rfl
  | 37, _ => rfl
  | 38, _ => rfl
  | 39, _ => by
    show (g.setIfInBounds 0 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega)]
  | 40, _ => rfl
  | 41, _ => by
    show ((g.setIfInBounds 20 _).setIfInBounds 19 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega), Vector.getElem_setIfInBounds,
      ite_eq_right (by omega)]
  | 42, _ => by
    show ((g.setIfInBounds 22 _).setIfInBounds 21 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega), Vector.getElem_setIfInBounds,
      ite_eq_right (by omega)]
  | 43, _ => by
    show ((g.setIfInBounds 24 _).setIfInBounds 23 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega), Vector.getElem_setIfInBounds,
      ite_eq_right (by omega)]
  | 44, _ => by
    show ((g.setIfInBounds 29 _).setIfInBounds 30 _)[i] = g[i]
    rw [Vector.getElem_setIfInBounds, ite_eq_right (by omega), Vector.getElem_setIfInBounds,
      ite_eq_right (by omega)]
  | 45, _ => rfl
  | k + 46, hk => absurd hk (by omega)

theorem gAt_keep (i : Nat) (h1 : 25 ≤ i) (h2 : i ≤ 28) (hi : i < 31) :
    ∀ k, k ≤ 46 → (e.gAt k)[i] = e.g0[i]
  | 0, _ => rfl
  | k + 1, hk => by
    show (e.stepG k (e.gAt k))[i] = _
    rw [e.stepG_keep k (by omega) _ i h1 h2 hi, gAt_keep i h1 h2 hi k (by omega)]

/-- **At the return the callee-saved registers are the entry's.** -/
theorem g46_hi (i : Nat) (h1 : 19 ≤ i) (h2 : i < 31) : (e.gAt 46)[i] = e.g0[i] := by
  by_cases hk : 25 ≤ i ∧ i ≤ 28
  · exact e.gAt_keep i hk.1 hk.2 h2 46 (by decide)
  show (e.stepG 45 (e.stepG 44 (e.stepG 43 (e.stepG 42 (e.stepG 41 (e.gAt 41))))))[i] = _
  simp only [stepG, Vector.getElem_setIfInBounds]
  rcases (by omega : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 29 ∨ i = 30)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Ent

/-- The trace starts at the entry. -/
theorem pcAt0 (b : BitVec 64) (s : State) : (chosen b s).pcAt 0 = b + entry := by
  rw [pcAt_split _ 0 (by decide), show entry + BitVec.ofNat 64 (4 * idx 0) = entry by decide]
  rfl

/-- **The memory frame**, modulo the TBI tag (D2473: from `Inv.fr`). -/
theorem memFrame [IsaWitness.ModelIface.Step.StepFacts] {e : Ent} {s t : State}
    (_h0 : Inv e s 0 s) (h46 : Inv e s 46 t) :
    KitMem.OwnWritesView s t (KitMem.TagClosed e.foot) := by
  intro x hx hf
  rw [← SeeResetView.el0ReadByte?_seeReset t, ← SeeResetView.el0ReadByte?_seeReset s]
  refine h46.fr x hx (fun r hr hin => hf ?_)
  obtain ⟨j, hj, htag⟩ := hin
  exact ⟨r.1 + BitVec.ofNat 64 j, ⟨r, hr, j, hj, rfl⟩, htag⟩

/-- **The system frame.** -/
theorem sysFrame {e : Ent} {s t : State} (h46 : Inv e s 46 t) : SysFrame s t := h46.sys

/-- **The ABI frame.** -/
theorem abiFrame {e : Ent} {s t : State}
    (h0 : Inv e s 0 s) (h46 : Inv e s 46 t)
    (hel : s.regs.PSTATE.EL = 0#2) : AbiFrame s t := by
  refine ⟨fun i hi h19 => ?_, ?_, ?_⟩
  · rw [h46.gpr, h0.gpr, e.g46_hi i h19 hi]
    rfl
  · rw [h46.sp, h0.sp]
    simp [Ent.spAt]
  · have h := congrArg (fun q : Regs => q.PSTATE.EL)
      (h46.sys (Loc.pstate .EL) (by simp [sysLocs, S3RebuildCfg.rebuildLocs, S3RebuildCfg.rLocs]))
    simp only [Loc.copy] at h
    exact h.symm.trans hel

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
