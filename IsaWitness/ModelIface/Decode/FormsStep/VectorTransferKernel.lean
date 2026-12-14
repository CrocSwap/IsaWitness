/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorTransfer` (all 9 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel

variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem bump_regs (k : Nat) (s : State) : (bumpState k s).regs = s.regs := rfl

private theorem v10RangeFoldRelated {β γ : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : γ → Nat → γ) (embed : γ → β) (init : γ) (s : State)
    (ok : ∀ (i : Nat), i < n → ∀ c, body i (embed c) s = .ok (.yield (embed (step c i))) s) :
    (forIn (m := SailM) (RangeFold.bounds n) (embed init) body) s =
      .ok (embed ((List.range' 0 n).foldl step init)) s :=
  hRF.runIndexed n body step (fun _ => embed) init s ok

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))


inductive ElemSize where
  | byte | half | word | double
  deriving DecidableEq

namespace ElemSize

def tag : ElemSize → Nat
  | .byte => 0
  | .half => 1
  | .word => 2
  | .double => 3

def bits (size : ElemSize) : Nat := 8 <<< size.tag

def decode (imm : BitVec 5) : Option ElemSize :=
  if imm.getLsbD 0 then some .byte
  else if imm.getLsbD 1 then some .half
  else if imm.getLsbD 2 then some .word
  else if imm.getLsbD 3 then some .double
  else none

def lane (size : ElemSize) (imm : BitVec 5) : Nat :=
  imm.toNat / (2 ^ (size.tag + 1))

def otherLane (size : ElemSize) (imm : BitVec 4) : Nat :=
  imm.toNat / (2 ^ size.tag)

def indexedWidth (imm : BitVec 5) : Nat := dataSize (decide (16 ≤ imm.toNat))
def otherWidth (imm : BitVec 4) : Nat := dataSize (decide (8 ≤ imm.toNat))

def dupWidth (size : ElemSize) (scalar wide : Bool) : Nat :=
  if scalar then size.bits else dataSize wide

def dupCount (size : ElemSize) (scalar wide : Bool) : Nat :=
  size.dupWidth scalar wide / size.bits

end ElemSize


-- CORE: ARM's low-bit size marker and remaining lane bits determine legal vector geometry.

namespace ElemSize

theorem pos (size : ElemSize) : 0 < size.bits := by cases size <;> decide

theorem legal (size : ElemSize) : Width size.bits := by cases size <;> simp [Width, bits, tag]

theorem lane_fits (size : ElemSize) (imm : BitVec 5) :
    (size.lane imm + 1) * size.bits ≤ indexedWidth imm := by
  have upper : imm.toNat < 32 := imm.isLt
  cases size <;> by_cases high : 16 ≤ imm.toNat <;>
    simp [lane, bits, tag, indexedWidth, dataSize, high] <;> omega

theorem lane_fits128 (size : ElemSize) (imm : BitVec 5) :
    (size.lane imm + 1) * size.bits ≤ 128 := by
  have bound := size.lane_fits imm
  by_cases high : 16 ≤ imm.toNat <;> simp [indexedWidth, dataSize, high] at bound <;> omega

theorem otherLane_fits (size : ElemSize) (imm : BitVec 4) :
    (size.otherLane imm + 1) * size.bits ≤ otherWidth imm := by
  have upper : imm.toNat < 16 := imm.isLt
  cases size <;> by_cases high : 8 ≤ imm.toNat <;>
    simp [otherLane, bits, tag, otherWidth, dataSize, high] <;> omega

theorem dupWidth_legal (size : ElemSize) (scalar wide : Bool) :
    Width (size.dupWidth scalar wide) := by
  cases scalar
  · exact dataSize_legal wide
  · exact size.legal

theorem dupCovers (size : ElemSize) (scalar wide : Bool) :
    size.dupCount scalar wide * size.bits = size.dupWidth scalar wide := by
  cases size <;> cases scalar <;> cases wide <;> decide

end ElemSize


def lowestTag (imm : BitVec 5) : Int :=
  if imm == 0#5 then 5 else ((ElemSize.decode imm).map fun size => (size.tag : Int)).getD 4



theorem cases1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem cases4 (x : BitVec 4) : x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x =
    6#4 ∨ x = 7#4 ∨ x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x =
    15#4 := by
  have upper : x.toNat < 16 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
      x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases vals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))))))))))))

theorem cases5 (x : BitVec 5) : x = 0#5 ∨ x = 1#5 ∨ x = 2#5 ∨ x = 3#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x =
    6#5 ∨ x = 7#5 ∨ x = 8#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5 ∨ x =
    15#5 ∨ x = 16#5 ∨ x = 17#5 ∨ x = 18#5 ∨ x = 19#5 ∨ x = 20#5 ∨ x = 21#5 ∨ x = 22#5 ∨ x = 23#5 ∨
    x = 24#5 ∨ x = 25#5 ∨ x = 26#5 ∨ x = 27#5 ∨ x = 28#5 ∨ x = 29#5 ∨ x = 30#5 ∨ x = 31#5 := by
  have upper : x.toNat < 32 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
      x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 ∨ x.toNat = 16 ∨ x.toNat = 17 ∨
      x.toNat = 18 ∨ x.toNat = 19 ∨ x.toNat = 20 ∨ x.toNat = 21 ∨ x.toNat = 22 ∨ x.toNat = 23 ∨
      x.toNat = 24 ∨ x.toNat = 25 ∨ x.toNat = 26 ∨ x.toNat = 27 ∨ x.toNat = 28 ∨ x.toNat = 29 ∨
      x.toNat = 30 ∨ x.toNat = 31 := by omega
  rcases vals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq
      h))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))))))))))

theorem lowest5 (imm : BitVec 5) : LowestSetBit imm = lowestTag imm := by
  rcases cases5 imm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lane5 (imm : BitVec 5) :
    (Sail.BitVec.extractLsb imm 4 (Sail.Int.toNatChecked (LowestSetBit imm + 1))).toNat =
      ((ElemSize.decode imm).map fun size => size.lane imm).getD 0 := by
  rcases cases5 imm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem width4 (imm : BitVec 4) :
    (if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access imm 3]) == 1#1) = true
      then (128 : Int) else 64) = (ElemSize.otherWidth imm : Int) := by
  rcases cases4 imm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide +kernel

theorem lane4 (imm : BitVec 4) (size : ElemSize) :
    (Sail.BitVec.extractLsb imm 3 size.tag).toNat = size.otherLane imm := by
  cases size <;> rcases cases4 imm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def repeatElement {width size : Nat} (count : Nat) (element : BitVec size) : BitVec width :=
  (List.range' 0 count).foldl (fun r j => insert r j size element) 0

noncomputable def fillLoop {datasize esize : Nat} (elements : Int) (element : BitVec esize)
    (result : BitVec datasize) : SailM (BitVec datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := result
        for e in [loop_e_lower:loop_e_upper:1]i do
          let result := loop_vars
          loop_vars ← do (Elem_set result e esize (Sail.BitVec.castWidth element))
        (pure loop_vars)) ) : SailM (BitVec datasize) )



private noncomputable def fillStep {width size : Nat} (element : BitVec size)
    (e : Int) (result : BitVec width) : SailM (ForInStep (BitVec width)) := do
  let next ← Elem_set result e size (Sail.BitVec.castWidth element)
  pure (.yield next)

theorem fillLoop_run {width size count : Nat} (positive : 0 < size) (covers : count * size = width)
    (element : BitVec size) (seed : BitVec width) (s : State) :
    fillLoop count element seed s = .ok (repeatElement count element) s := by
  have step (j : Nat) (hj : j < count) (v : BitVec width) (t : State) :
      fillStep element j v t = .ok (.yield (insert v j size element)) t := by
    have inside : (j + 1) * size ≤ width := by
      rw [← covers]
      exact Nat.mul_le_mul_right _ hj
    simp only [fillStep, bind, EStateM.bind, Sail.BitVec.castWidth_eq,
      insert_run v _ _ _ inside, pure, EStateM.pure]
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds count) seed (fillStep element)) (fun v => pure v) s = _
  simp only [EStateM.bind, v10RangeFoldRun _ _ _ step, pure, EStateM.pure, repeatElement,
      insert_aligned _ _ _ positive]
  exact congrArg (fun v => EStateM.Result.ok v s) (fold_seed (fun _ => element) positive covers
      seed 0)



def readGpr (n : Fin 32) (r : Regs) : BitVec 64 :=
  if n.val = 31 then 0 else r.gpr[n.val]?.getD 0

def readGeneral (size : ElemSize) (n : Fin 32) (r : Regs) : BitVec size.bits :=
  match size with
  | .byte => BitVec.extractLsb 7 0 (readGpr n r)
  | .half => BitVec.extractLsb 15 0 (readGpr n r)
  | .word => BitVec.extractLsb 31 0 (readGpr n r)
  | .double => readGpr n r

def copyReads : List Loc := VectorResult.reads ++ (List.finRange 31).map Loc.gpr

inductive Source where
  | vector
  | general
  deriving DecidableEq

def Source.value (source : Source) (size : ElemSize) (inputWidth lane : Nat) (n : Fin 32)
    (r : Regs) : BitVec size.bits :=
  match source with
  | .vector => element (readV n inputWidth r) lane size.bits
  | .general => readGeneral size n r

def Source.dupDraw : Source → Nat
  | .vector => 4102
  | .general => 4103

def dupValue (source : Source) (size : ElemSize) (scalar wide : Bool) (inputWidth lane : Nat)
    (n : Fin 32) (r : Regs) : BitVec (size.dupWidth scalar wide) :=
  repeatElement (size.dupCount scalar wide) (source.value size inputWidth lane n r)

noncomputable def dupModel (source : Source) (size : ElemSize) (scalar wide : Bool) (inputWidth
    lane : Nat)
    (d n : Fin 32) : SailM Unit :=
  let width := size.dupWidth scalar wide
  let count := size.dupCount scalar wide
  match source with
  | .vector =>
      execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd d.val width count size.bits
          inputWidth lane n.val
  | .general =>
      execute_aarch64_instrs_vector_transfer_integer_dup d.val width count size.bits n.val

def insValue (source : Source) (size : ElemSize) (inputWidth srcLane dstLane : Nat)
    (d n : Fin 32) (r : Regs) : BitVec 128 :=
  insert (readV d 128 r) dstLane size.bits (source.value size inputWidth srcLane n r)

noncomputable def insModel (source : Source) (size : ElemSize) (inputWidth srcLane dstLane : Nat)
    (d n : Fin 32) : SailM Unit :=
  match source with
  | .vector =>
      execute_aarch64_instrs_vector_transfer_vector_insert d.val dstLane size.bits inputWidth
          n.val srcLane
  | .general =>
      execute_aarch64_instrs_vector_transfer_integer_insert d.val 128 size.bits dstLane n.val



/-! `readGeneral_run`, used by `Arch.Shadow.RegisterQueries`: moved down from
    `Forms.VectorTransfer.CopyProgram`
(port layering fix; name unchanged). -/

theorem readGeneral_run (size : ElemSize) (n : Fin 32) (s : State) :
    X_read n.val size.bits s = .ok (readGeneral size n s.regs) s := by
  cases size
  case byte =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        hGPR.x_read8_total_spec n.val s n.isLt
  case half =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        hGPR.x_read16_total_spec n.val s n.isLt
  case word =>
    simpa [readGeneral, readGpr, ElemSize.bits, ElemSize.tag, apply_ite] using
        hGPR.x_read32_total_spec n.val s n.isLt
  case double =>
    exact hGPR.x_read64_total_spec n.val s n.isLt






private theorem dupWidthBool (size : ElemSize) (scalar wide : Bool) :
    let width := size.dupWidth scalar wide
    (((((width == 8) || (width == 16)) || (width == 32)) || (width == 64)) || (width == 128)) =
        true := by
  cases size <;> cases scalar <;> cases wide <;> decide

private theorem elemWidthBool (size : ElemSize) :
    ((((size.bits == 8) || (size.bits == 16)) || (size.bits == 32)) || (size.bits == 64)) = true
        := by
  cases size <;> decide

private theorem dupModel_vector_run (size : ElemSize) (scalar wide : Bool) (inputWidth lane : Nat)
    (d n : Fin 32) (legal : Width inputWidth) (inside : (lane + 1) * size.bits ≤ inputWidth) :
    VectorResult.ResultEquation (dupModel .vector size scalar wide inputWidth lane d n)
      [4102] d (dupValue .vector size scalar wide inputWidth lane n) := by
  intro s
  unfold dupModel execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd
  let width := size.dupWidth scalar wide
  let count := size.dupCount scalar wide
  change (do
    CheckFPAdvSIMDEnabled64 ()
    let operand ← Sail.BitVec.castWidth (m := inputWidth) <$> V_read n.val inputWidth
    let result ← Sail.BitVec.castWidth (m := width) <$> (do
      undefined_bitvector_at (← PreSail.occLabel 4102) (Sail.Int.toNatChecked (width : Int)))
    let e ← Sail.BitVec.castWidth (m := size.bits) <$> Elem_read operand (lane : Int) size.bits
    let result ← fillLoop count e result
    ArmFull.assert (((((width == 8) || (width == 16)) || (width == 32)) || (width == 64)) ||
      (width == 128)) "sail-inputs/15-instrs64.sail:10473.56-10473.57"
    V_set d.val width (Sail.BitVec.castWidth result)) s = _
  have read (t : State) := readV_run n inputWidth legal t
  have elem (v : BitVec inputWidth) (t : State) := element_run v lane size.bits inside t
  have fill (e : BitVec size.bits) (seed : BitVec width) (t : State) :=
    show fillLoop (count : Int) e seed t = .ok (repeatElement count e) t from
      fillLoop_run size.pos (size.dupCovers scalar wide) e seed t
  have fits : (((((width == 8) || (width == 16)) || (width == 32)) || (width == 64)) ||
      (width == 128)) = true := dupWidthBool size scalar wide
  cases check : AArch64_CheckFPAdvSIMDEnabled () s with
  | error er t => simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, check]
  | ok unused t =>
    simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, check, Functor.map, EStateM.map, read,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, elem, fill, ArmFull.assert,
      PreSail.assert, fits, ↓reduceIte, dupValue, Source.value, BtiStep.bumpsState, List.foldl_cons,
      List.foldl_nil] <;> rfl

private theorem dupModel_general_run (size : ElemSize) (scalar wide : Bool) (inputWidth lane : Nat)
    (d n : Fin 32) :
    VectorResult.ResultEquation (dupModel .general size scalar wide inputWidth lane d n)
      [4103] d (dupValue .general size scalar wide inputWidth lane n) := by
  intro s
  unfold dupModel execute_aarch64_instrs_vector_transfer_integer_dup
  let width := size.dupWidth scalar wide
  let count := size.dupCount scalar wide
  change (do
    CheckFPAdvSIMDEnabled64 ()
    ArmFull.assert ((((size.bits == 8) || (size.bits == 16)) || (size.bits == 32)) ||
      (size.bits == 64)) "sail-inputs/15-instrs64.sail:10541.48-10541.49"
    let e ← Sail.BitVec.castWidth (m := size.bits) <$> X_read n.val size.bits
    let result ← Sail.BitVec.castWidth (m := width) <$> (do
      undefined_bitvector_at (← PreSail.occLabel 4103) (Sail.Int.toNatChecked (width : Int)))
    let result ← fillLoop count e result
    V_set d.val width (Sail.BitVec.castWidth result)) s = _
  have fill (e : BitVec size.bits) (seed : BitVec width) (t : State) :=
    show fillLoop (count : Int) e seed t = .ok (repeatElement count e) t from
      fillLoop_run size.pos (size.dupCovers scalar wide) e seed t
  cases check : AArch64_CheckFPAdvSIMDEnabled () s with
  | error er t => simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, check]
  | ok unused t =>
    simp only [CheckFPAdvSIMDEnabled64, bind, EStateM.bind, check, Functor.map, EStateM.map,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, readGeneral_run, fill,
          ArmFull.assert,
      PreSail.assert, elemWidthBool, ↓reduceIte, dupValue, Source.value, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl

theorem dupModel_run (source : Source) (size : ElemSize) (scalar wide : Bool) (inputWidth lane :
    Nat)
    (d n : Fin 32) (legal : Width inputWidth) (inside : (lane + 1) * size.bits ≤ inputWidth) :
    VectorResult.ResultEquation (dupModel source size scalar wide inputWidth lane d n)
      [source.dupDraw] d (dupValue source size scalar wide inputWidth lane n) := by
  cases source
  · exact dupModel_vector_run size scalar wide inputWidth lane d n legal inside
  · exact dupModel_general_run size scalar wide inputWidth lane d n


theorem insModel_run (source : Source) (size : ElemSize) (inputWidth srcLane dstLane : Nat)
    (d n : Fin 32) (legal : Width inputWidth) (srcFit : (srcLane + 1) * size.bits ≤ inputWidth)
    (dstFit : (dstLane + 1) * size.bits ≤ 128) :
    VectorResult.ResultEquation (insModel source size inputWidth srcLane dstLane d n) []
      d (insValue source size inputWidth srcLane dstLane d n) := by
  intro s
  have read (t : State) := readV_run n inputWidth legal t
  have readDst (t : State) := readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) t
  have elem (v : BitVec inputWidth) (t : State) := element_run v srcLane size.bits srcFit t
  have put (v : BitVec 128) (e : BitVec size.bits) (t : State) := insert_run v dstLane size.bits e
      dstFit t
  cases source <;> cases check : AArch64_CheckFPAdvSIMDEnabled () s <;>
    simp only [insModel, execute_aarch64_instrs_vector_transfer_vector_insert,
      execute_aarch64_instrs_vector_transfer_integer_insert, CheckFPAdvSIMDEnabled64, check,
      bind, EStateM.bind, Functor.map, EStateM.map, read, readDst, elem, put,
          Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, elemWidthBool, ↓reduceIte, readGeneral_run, pure,
          EStateM.pure,
      insValue, Source.value, BtiStep.bumpsState, List.foldl_nil] <;> rfl



def moveWidth (wide : Bool) : Nat := if wide then 64 else 32

def moveAllowed (signed wide : Bool) (size : ElemSize) : Bool :=
  if signed then (size.tag < 2) || (wide && size.tag == 2)
  else if wide then size.tag == 3 else size.tag < 3

def extend (signed : Bool) {n : Nat} (x : BitVec n) (width : Nat) : BitVec width :=
  if signed then Sail.BitVec.castWidth (sign_extend x width) else Sail.BitVec.zeroExtend x width

def moveValue (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat) (n : Fin 32)
    (r : Regs) : BitVec 64 :=
  Sail.BitVec.zeroExtend (extend signed (element (readV n idxdsize r) lane size.bits) (moveWidth
      wide)) 64

def moveProg (lane : Nat) (d : BitVec 5) (result : Regs → BitVec 64) : Prog :=
  if lane = 0 then checkFpen (GprResult.prog [] d result)
  else checkAdvSimd (GprResult.prog [] d result)

noncomputable def moveModel (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) : SailM Unit :=
  if signed then execute_aarch64_instrs_vector_transfer_integer_move_signed
    d.toNat (moveWidth wide) size.bits idxdsize lane n.val
  else execute_aarch64_instrs_vector_transfer_integer_move_unsigned
    d.toNat (moveWidth wide) size.bits idxdsize lane n.val



theorem moveAllowed_fits (signed wide : Bool) (size : ElemSize)
    (h : moveAllowed signed wide size = true) : size.bits ≤ moveWidth wide := by
  cases signed <;> cases wide <;> cases size <;> first | contradiction | decide

private theorem extend_run (signed : Bool) {n : Nat} (x : BitVec n) (width : Nat)
    (positive : 0 < n) (fits : n ≤ width) (s : State) :
    Extend x width (!signed) s = .ok (extend signed x width) s := by
  cases signed <;>
    simp [Extend, extend, Sail.BitVec.length, ArmFull.assert, PreSail.assert, positive, fits,
      bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]



private noncomputable def moveGate (lane : Nat) : SailM Unit :=
  if lane = 0 then AArch64_CheckFPEnabled () else AArch64_CheckFPAdvSIMDEnabled ()

private theorem gate_eq (lane : Nat) :
    (if ((lane : Int) == 0) = true then CheckFPEnabled64 () else CheckFPAdvSIMDEnabled64 ()) =
        moveGate lane := by
  have h : (lane : Int) = 0 ↔ lane = 0 := by omega
  simp only [moveGate, beq_iff_eq, h, CheckFPEnabled64, CheckFPAdvSIMDEnabled64]

private theorem set_result (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) (t : State) :
    X_set d.toNat (moveWidth wide)
      (extend signed (element (readV n idxdsize t.regs) lane size.bits) (moveWidth wide)) t =
    (GprResult.prog [] d (moveValue signed wide size idxdsize lane n)).run t := by
  rw [hGprRes.run]
  cases wide
  · change X_set d.toNat 32 (extend signed (element (readV n idxdsize t.regs) lane size.bits) 32)
      t = _
    rw [hGPR.x_write32_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, moveValue, moveWidth, hd, ↓reduceIte,
        BtiStep.bumpsState, List.foldl_nil] <;> rfl
  · change X_set d.toNat 64 (extend signed (element (readV n idxdsize t.regs) lane size.bits) 64)
      t = _
    rw [hGPR.x_write64_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, moveValue, moveWidth, hd, ↓reduceIte,
        BtiStep.bumpsState, List.foldl_nil, Sail.BitVec.zeroExtend,
        BitVec.setWidth_eq] <;> rfl

private noncomputable def moveTail (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) : SailM Unit :=
  if signed then do
    let op ← Sail.BitVec.castWidth (m := idxdsize) <$> V_read n.val idxdsize
    let e ← Sail.BitVec.castWidth (m := size.bits) <$> Elem_read op (lane : Int) size.bits
    X_set d.toNat (moveWidth wide) (Sail.BitVec.castWidth (sign_extend e (moveWidth wide)))
  else do
    let op ← Sail.BitVec.castWidth (m := idxdsize) <$> V_read n.val idxdsize
    ArmFull.assert (moveWidth wide ≥b size.bits) "sail-inputs/15-instrs64.sail:52593.42-52593.43"
    let e ← Sail.BitVec.castWidth (m := size.bits) <$> Elem_read op (lane : Int) size.bits
    X_set d.toNat (moveWidth wide) (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend e (moveWidth
        wide)))

private theorem move_bind (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) :
    moveModel signed wide size idxdsize lane d n =
      EStateM.bind (moveGate lane) (fun _ => moveTail signed wide size idxdsize lane d n) := by
  rw [← gate_eq]
  cases signed <;> split <;>
    simp only [moveModel, moveTail, Bool.false_eq_true, ↓reduceIte,
      execute_aarch64_instrs_vector_transfer_integer_move_signed,
      execute_aarch64_instrs_vector_transfer_integer_move_unsigned, *] <;> rfl

private theorem moveTail_run (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) (legal : Width idxdsize)
    (inside : (lane + 1) * size.bits ≤ idxdsize) (fit : size.bits ≤ moveWidth wide) (s : State) :
    moveTail signed wide size idxdsize lane d n s =
      (GprResult.prog [] d (moveValue signed wide size idxdsize lane n)).run s := by
  have read := readV_run n idxdsize legal s
  have elem := element_run (readV n idxdsize s.regs) lane size.bits inside s
  have fitBool : (moveWidth wide ≥b size.bits) = true := decide_eq_true fit
  cases signed <;>
    simp only [moveTail, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, Functor.map,
        EStateM.map,
      read, Sail.BitVec.castWidth_eq, elem, ArmFull.assert, PreSail.assert, fitBool, pure,
          EStateM.pure] <;>
    first
    | simpa only [extend, Bool.false_eq_true, ↓reduceIte] using set_result false wide size
        idxdsize lane d n s
    | simpa only [extend, ↓reduceIte, Sail.BitVec.castWidth_eq] using set_result true wide size
        idxdsize lane d n s

theorem moveModel_run (signed wide : Bool) (size : ElemSize) (idxdsize lane : Nat)
    (d : BitVec 5) (n : Fin 32) (legal : Width idxdsize)
    (inside : (lane + 1) * size.bits ≤ idxdsize) (fit : size.bits ≤ moveWidth wide)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    moveModel signed wide size idxdsize lane d n s =
      (moveProg lane d (moveValue signed wide size idxdsize lane n)).run s := by
  have gate : (moveProg lane d (moveValue signed wide size idxdsize lane n)).run s =
      EStateM.bind (moveGate lane) (fun _ =>
        (GprResult.prog [] d (moveValue signed wide size idxdsize lane n)).run) s := by
    by_cases zero : lane = 0
    · simpa only [moveProg, moveGate, zero, ↓reduceIte] using
        (hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0).symm
    · simpa only [moveProg, moveGate, zero, ↓reduceIte] using
        (hSA.checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0).symm
  rw [gate, move_bind]
  have body : moveTail signed wide size idxdsize lane d n =
      (GprResult.prog [] d (moveValue signed wide size idxdsize lane n)).run :=
    funext (moveTail_run signed wide size idxdsize lane d n legal inside fit)
  rw [body]



def CollectState (regs : Nat) := Fin 32 × BitVec (128 * regs)

def byteCount (wide : Bool) : Nat := dataSize wide / 8

def lookupStep {width regs : Nat} (table : BitVec (128 * regs)) (indices : BitVec width)
    (acc : Int × BitVec width) (lane : Nat) : Int × BitVec width :=
  let index := (element indices lane 8).toNat
  (index, if index < 16 * regs then insert acc.2 lane 8 (element table index 8) else acc.2)

noncomputable def tableModel (isTbl wide : Bool) (regs : Nat) (d m n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_transfer_vector_table d.val (dataSize wide) (byteCount wide)
    isTbl m.val n.val regs



def nextReg (n : Fin 32) : Fin 32 := ⟨(n.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

private theorem wrap (n : Fin 32) : fmod_int ((n.val : Int) + 1) 32 = ((nextReg n).val : Int) := by
  have nonnegative : 0 ≤ (n.val : Int) + 1 := by omega
  have neg : ((n.val : Int) + 1 <b 0) = false := decide_eq_false (by omega)
  have positiveDivisor : ((32 : Int) <b 0) = false := by decide
  simp only [fmod_int, fdiv_int, neg, Bool.false_and, positiveDivisor, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg nonnegative, nextReg]
  omega

private def embed {regs : Nat} (v : CollectState regs) : Int × BitVec (128 * regs) :=
  ((v.1.val : Int), v.2)

def collectStep {regs : Nat} (r : Regs) (v : CollectState regs) (i : Nat) :
    CollectState regs :=
  (nextReg v.1, insert v.2 i 128 (readV v.1 128 r))

private noncomputable def collectBody {regs : Nat} (i : Int)
    (acc : Int × BitVec (128 * regs)) : SailM (ForInStep (Int × BitVec (128 * regs))) := do
  let (n, table) := acc
  let v ← V_read n 128
  let table := Sail.BitVec.updateSubrange table
    (Sail.Int.toNatChecked (128 * i + 127)) (Sail.Int.toNatChecked (128 * i))
        (Sail.BitVec.castWidth v)
  pure (.yield (fmod_int (n + 1) 32, table))

private theorem collectBody_run {regs : Nat} (i : Nat) (_hi : i < regs)
    (c : CollectState regs) (s : State) :
    collectBody i (embed c) s = .ok (.yield (embed (collectStep s.regs c i))) s := by
  rcases c with ⟨n, table⟩
  have read := readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s
  have lo : (128 : Int) * i = (i : Int) * 128 := by omega
  have hi : (128 : Int) * i + 127 = ((i : Int) + 1) * 128 - 1 := by omega
  simp only [collectBody, embed, bind, EStateM.bind, read, pure, EStateM.pure, collectStep,
    wrap, VectorLanes.insert] <;> rw [hi, lo] <;> rfl

private noncomputable def collectLoop (regs : Nat) (n : Int) (table : BitVec (128 * regs)) :
    SailM (Int × BitVec (128 * regs)) :=
  (( do
      let loop_i_lower : Nat := 0
      let loop_i_upper : Nat := (Sail.Int.toNatChecked ((regs -i 1)))
      (do
        let mut loop_vars := (n, table)
        for i in [loop_i_lower:loop_i_upper:1]i do
          let (n, table) := loop_vars
          loop_vars ← do
            let w__0 ← (( do (V_read n 128) ) : SailM (BitVec 128) )
            let table :=
              ((Sail.BitVec.updateSubrange table (Sail.Int.toNatChecked (((128 *i i) +i 127)))
                (Sail.Int.toNatChecked ((128 *i i))) (Sail.BitVec.castWidth w__0)) : (BitVec (128
                    * regs)))
            let n : Int := (fmod_int (n +i 1) 32)
            (pure ((n, table)))
        (pure loop_vars)) ) : SailM (Int × (BitVec (128 * regs))) )

private theorem rangeStop (n : Nat) (hn : 0 < n) :
    ((Sail.Int.toNatChecked ((n : Int) - 1) : Nat) : Int) = (n : Int) - 1 := by
  rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
  omega

def collect (regs : Nat) (n : Fin 32) (r : Regs) : BitVec (128 * regs) :=
  ((List.range' 0 regs).foldl (collectStep r) (n, 0)).2

private theorem collectLoop_run (regs : Nat) (hn : 0 < regs) (n : Fin 32) (s : State) :
    collectLoop regs n.val 0 s =
      .ok (embed ((List.range' 0 regs).foldl (collectStep s.regs) (n, 0))) s := by
  unfold collectLoop
  simp only [rangeStop regs hn]
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds regs) (embed (n, 0)) collectBody)
    (fun v => pure v) s = _
  have h := v10RangeFoldRelated regs collectBody (collectStep s.regs) embed (n, 0) s
    (fun i hi c => collectBody_run i hi c s)
  simp only [EStateM.bind, h, pure, EStateM.pure]

private theorem bytes_fit (wide : Bool) : byteCount wide * 8 = dataSize wide := by
  cases wide <;> decide

private theorem bytes_pos (wide : Bool) : 0 < byteCount wide := by
  cases wide <;> decide

private noncomputable def lookupBody {width regs : Nat} (table : BitVec (128 * regs)) (indices :
    BitVec width)
    (i : Int) (acc : Int × BitVec width) : SailM (ForInStep (Int × BitVec width)) := do
  let result := acc.2
  let w__2 ← (( do (Elem_read indices i 8) ) : SailM (BitVec 8) )
  let index : Int := ((BitVec.toNat w__2) : Int)
  let index : Int := index
  let result ← (( do
    if ((index <b (16 *i regs)) : Bool)
    then
      (do
        let w__3 ← (( do (Elem_read table index 8) ) : SailM (BitVec 8) )
        (Elem_set result i 8 w__3))
    else (pure (result)) ) : SailM (BitVec width) )
  let modified ← pure ((index, result))
  pure (.yield modified)

private theorem lookupBody_run {wide : Bool} {regs : Nat} (table : BitVec (128 * regs))
    (indices : BitVec (dataSize wide)) (i : Nat) (hi : i < byteCount wide)
    (acc : Int × BitVec (dataSize wide)) (s : State) :
    lookupBody table indices i acc s = .ok (.yield (lookupStep table indices acc i)) s := by
  have inside : (i + 1) * 8 ≤ dataSize wide := by
    rw [← bytes_fit wide]
    omega
  let j := (element indices i 8).toNat
  have hj : (element indices i 8).toNat = j := rfl
  have test : (((j : Int) <b (16 *i regs)) = true) ↔ j < 16 * regs := by simp; omega
  by_cases hit : j < 16 * regs
  · have inTable : (j + 1) * 8 ≤ 128 * regs := by omega
    have hr := element_run table j 8 inTable s
    have hw := insert_run acc.2 i 8 (element table j 8) inside s
    simp only [lookupBody, lookupStep, bind, EStateM.bind, pure, EStateM.pure,
      element_run indices i 8 inside, hj, test, hit, ↓reduceIte, hr, hw] <;> rfl
  · simp only [lookupBody, lookupStep, bind, EStateM.bind, pure, EStateM.pure,
      element_run indices i 8 inside, hj, test, hit, ↓reduceIte] <;> rfl

private noncomputable def lookupLoop {datasize regs : Nat} (elements : Nat)
    (indices : BitVec datasize) (table : BitVec (128 * regs)) (index : Int) (result : BitVec
        datasize) :
    SailM (Int × BitVec datasize) :=
  (( do
      let loop_i_lower : Nat := 0
      let loop_i_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
      (do
        let mut loop_vars := (index, result)
        for i in [loop_i_lower:loop_i_upper:1]i do
          let (index, result) := loop_vars
          loop_vars ← do
            let w__2 ← (( do (Elem_read indices i 8) ) : SailM (BitVec 8) )
            let index : Int := ((BitVec.toNat w__2) : Int)
            let index : Int := index
            let result ← (( do
              if ((index <b (16 *i regs)) : Bool)
              then
                (do
                  let w__3 ← (( do (Elem_read table index 8) ) : SailM (BitVec 8) )
                  (Elem_set result i 8 w__3))
              else (pure (result)) ) : SailM (BitVec datasize) )
            (pure ((index, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec datasize)) )

private theorem lookupLoop_run {wide : Bool} {regs : Nat} (table : BitVec (128 * regs))
    (indices result : BitVec (dataSize wide)) (index : Int) (s : State) :
    lookupLoop (byteCount wide) indices table index result s =
      .ok ((List.range' 0 (byteCount wide)).foldl (lookupStep table indices) (index, result)) s :=
          by
  unfold lookupLoop
  simp only [rangeStop _ (bytes_pos wide)]
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds (byteCount wide))
    (index, result) (lookupBody table indices)) (fun v => pure v) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (lookupBody_run table indices), pure,
      EStateM.pure]

private theorem discardFirst {width regs : Nat} (table : BitVec (128 * regs)) (indices : BitVec
    width)
    (lanes : List Nat) (index : Int) (result : BitVec width) :
    (lanes.foldl (lookupStep table indices) (index, result)).2 =
      (lanes.foldl (lookupStep table indices) (0, result)).2 := by
  cases lanes <;> rfl

def tableValue (isTbl wide : Bool) (regs : Nat) (d m n : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  let table := collect regs n r
  let indices := readV m (dataSize wide) r
  let seed := if isTbl then 0 else readV d (dataSize wide) r
  ((List.range' 0 (byteCount wide)).foldl (lookupStep table indices) (0, seed)).2


private noncomputable def tablePhases (isTbl wide : Bool) (regs : Nat) (d m n : Fin 32) : SailM
    Unit := do
  let datasize := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let indices ← Sail.BitVec.castWidth (m := datasize) <$> V_read m.val datasize
  let table : BitVec (128 * regs) := Sail.BitVec.castWidth
    (Zeros (n := Sail.Int.toNatChecked (128 *i (regs : Int))))
  let index ← undefined_int_at (← PreSail.occLabel 5019) ()
  let (_, table) ← collectLoop regs n.val table
  let result ← (do
    if isTbl then pure (Sail.BitVec.castWidth (Zeros (n := datasize)))
    else Sail.BitVec.castWidth (m := datasize) <$> V_read d.val datasize)
  let (_, result) ← lookupLoop (byteCount wide) indices table index result
  V_set d.val datasize (Sail.BitVec.castWidth result)

private theorem tablePhases_eq (isTbl wide : Bool) (regs : Nat) (d m n : Fin 32) :
    tableModel isTbl wide regs d m n = tablePhases isTbl wide regs d m n := by
  cases isTbl <;> rfl

theorem tableModel_run (isTbl wide : Bool) (regs : Nat) (hn : 0 < regs) (d m n : Fin 32) :
    VectorResult.ResultEquation (tableModel isTbl wide regs d m n) [5019] d
      (tableValue isTbl wide regs d m n) := by
  intro s
  rw [tablePhases_eq]
  have indices (t : State) := readV_run m (dataSize wide) (dataSize_legal wide) t
  have seed (t : State) := readV_run d (dataSize wide) (dataSize_legal wide) t
  have z {width out : Nat} : Sail.BitVec.castWidth (m := out) (Zeros (n := width)) = 0 := by
    unfold Zeros
    rw [Sail.BitVec.castWidth_eq]
    unfold Sail.BitVec.castWidth
    split
    · subst out
      rfl
    · rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [tablePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused t =>
    cases isTbl <;>
      simp only [tablePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map, indices, seed, occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt,
        get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, z, Sail.BitVec.castWidth_eq,
        collectLoop_run _ hn, embed, lookupLoop_run, discardFirst, bump_regs, tableValue,
        collect, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
        ↓reduceIte] <;> rfl



end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
