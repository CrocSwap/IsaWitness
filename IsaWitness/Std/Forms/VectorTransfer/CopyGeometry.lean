/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorPermute.Layout
public import IsaWitness.Std.Arch.VectorTransfer.CopyGeometry.Defs
import all IsaWitness.Std.Arch.VectorTransfer.CopyGeometry.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.SimdReg
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorTransfer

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
end IsaWitness.Std.Forms.VectorTransfer
