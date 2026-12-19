/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePreDefs
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Agree Loc Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

open Forms.AddSubShift

theorem baseFrame (rn : BitVec 5) (va : BitVec 64) :
    (if rn.toNat = 31 then spFp else xFp rn).Frames (wbRegs rn va) ∧
    ∀ s, base rn (writeback rn va s) = va := by
  by_cases h : rn.toNat = 31
  · constructor
    · unfold wbRegs
      simp only [h, ↓reduceIte]
      exact sp_frames va
    · intro s
      simp [base,writeback,wbRegs,h]
  · have hl : rn.toNat < 31 := by omega
    refine ⟨?_, ?_⟩
    · unfold wbRegs
      simp only [h,↓reduceIte]
      exact x_frames rn va
    · intro s
      simp [writeback, wbRegs, base, writeX64, rd64, h, hl]

private theorem fpAgree (rn : BitVec 5) (va : BitVec 64) (r u : Regs) :
    Agree (if rn.toNat = 31 then spFp else xFp rn) (wbRegs rn va r) (wbRegs rn va u) := by
  intro l hl
  by_cases h : rn.toNat = 31
  · simp only [h, ↓reduceIte, spFp, List.mem_singleton] at hl
    subst l
    simp only [wbRegs,h,↓reduceIte]
    rfl
  · have hi : rn.toNat < 31 := by omega
    simp only [h, ↓reduceIte, xFp, hi, ↓reduceDIte, List.mem_singleton] at hl
    subst l
    simp only [Loc.copy, wbRegs, writeX64, h, ↓reduceIte]
    congr 1
    ext i he
    by_cases e : rn.toNat = i
    · subst i
      simp
    · simp [Vector.getElem_set_ne, e]

theorem wbLow {rn : BitVec 5} {va : BitVec 64} {S : SLab} (hc : WbClosed rn va S)
    {s u : State} (h : SLow S s u) : SLow S (writeback rn va s) (writeback rn va u) := by
  refine slow_setRegs_pub (S := S) (M := S) (g := fun _ => wbRegs rn va)
    (g' := fun _ => wbRegs rn va) (fun _ => (baseFrame rn va).1) (fun _ => (baseFrame rn va).1)
    (fun _ _ _ => fpAgree rn va _ _) ?_ (fun _ => id)
    (fun _ => hc.inv _) (fun _ => hc.inv _) hc.state hc.state s u h
  intro l hl
  by_cases e : l ∈ (if rn.toNat = 31 then spFp else xFp rn)
  · exact .inl e
  refine .inr ⟨hl, ?_⟩
  intro w hw
  cases ho : w.overlaps l
  · rfl
  rcases overlaps_eq ho with rfl | ⟨i,rfl,_⟩ | ⟨i,rfl,_⟩
  · exact False.elim (e hw)
  all_goals
    unfold xFp spFp at hw
    split at hw <;> simp at hw

end
end IsaWitness.Release.TwoRun.Store
