module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting

/-! S7c: a passing route guard puts the word in its positive mask/value pattern. -/
open IsaWitness.ModelIface.Decode.SimdRouting

namespace IsaWitness.ModelIface.Decode.Raise

/-- The positive slice conjuncts of a guard as one mask/value pair; `either` and `invert` parts
contribute nothing. -/
@[expose] public def Guard.pos : Guard → BitVec 32 × BitVec 32
  | .slice lo width tag =>
    ((BitVec.allOnes width).setWidth 32 <<< lo, tag.setWidth 32 <<< lo)
  | .both l r => ((Guard.pos l).1 ||| (Guard.pos r).1, (Guard.pos l).2 ||| (Guard.pos r).2)
  | _ => (0#32, 0#32)

/-- Every slice of the guard lies inside the 32-bit word. -/
@[expose] public def Guard.fits : Guard → Bool
  | .slice lo width _ => lo + width ≤ 32
  | .both l r => Guard.fits l && Guard.fits r
  | .either l r => Guard.fits l && Guard.fits r
  | .invert g => Guard.fits g

theorem slice_pos (w : BitVec 32) (lo width : Nat) (tag : BitVec width) (fit : lo + width ≤ 32)
    (h : w.extractLsb' lo width = tag) :
    w &&& (BitVec.allOnes width).setWidth 32 <<< lo = tag.setWidth 32 <<< lo := by
  subst h
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  by_cases a : i < lo
  · simp [a]
  · by_cases b : i - lo < width
    · have : lo + (i - lo) = i := by omega
      simp [a, b, this, hi]
    · simp [a, b]

public theorem Guard.pos_sound (w : BitVec 32) :
    ∀ g : Guard, Guard.fits g = true → g.test w = true → w &&& (Guard.pos g).1 = (Guard.pos g).2
  | .slice lo width tag, fit, h => by
    simp only [Guard.fits, decide_eq_true_eq] at fit
    simp only [Guard.test, beq_iff_eq] at h
    exact slice_pos w lo width tag fit h
  | .both l r, fit, h => by
    simp only [Guard.fits, Bool.and_eq_true] at fit
    simp only [Guard.test, Bool.and_eq_true] at h
    have hl := Guard.pos_sound w l fit.1 h.1
    have hr := Guard.pos_sound w r fit.2 h.2
    show w &&& ((Guard.pos l).1 ||| (Guard.pos r).1) = (Guard.pos l).2 ||| (Guard.pos r).2
    rw [BitVec.and_or_distrib_left, hl, hr]
  | .either _ _, _, _ => by show w &&& 0#32 = 0#32; simp
  | .invert _, _, _ => by show w &&& 0#32 = 0#32; simp

end IsaWitness.ModelIface.Decode.Raise
