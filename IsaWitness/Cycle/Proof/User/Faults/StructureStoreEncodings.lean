/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

/-! # User Lane L5B (`M3`): `StructureStoreEncodings` — 16 SIMD structure store encodings (D1124) -/

@[expose] public section

open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- All 16 SIMD structure store forms (8 multiple + 8 single-lane). -/
def formsStructureStores : List Form :=
  [ .st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ]

namespace St1Mult
structure Fields where
  q : BitVec 1
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3072#14 ++ x.opHigh ++ 1#1 ++ x.opLow ++ x.size ++ x.rn ++ x.rt
end St1Mult

namespace St2Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 49160#18 ++ x.size ++ x.rn ++ x.rt
end St2Mult

namespace St3Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 49156#18 ++ x.size ++ x.rn ++ x.rt
end St3Mult

namespace St4Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 49152#18 ++ x.size ++ x.rn ++ x.rt
end St4Mult

namespace St1MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 100#9 ++ x.rm ++ x.opHigh ++ 1#1 ++ x.opLow ++ x.size ++ x.rn ++ x.rt
end St1MultPost

namespace St2MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 100#9 ++ x.rm ++ 8#4 ++ x.size ++ x.rn ++ x.rt
end St2MultPost

namespace St3MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 100#9 ++ x.rm ++ 4#4 ++ x.size ++ x.rn ++ x.rt
end St3MultPost

namespace St4MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 100#9 ++ x.rm ++ 0#4 ++ x.size ++ x.rn ++ x.rt
end St4MultPost

namespace St1Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3328#14 ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St1Lane

namespace St1LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 108#9 ++ x.rm ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St1LanePost

namespace St2Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3360#14 ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St2Lane

namespace St2LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 109#9 ++ x.rm ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St2LanePost

namespace St3Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3328#14 ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St3Lane

namespace St3LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 108#9 ++ x.rm ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St3LanePost

namespace St4Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3360#14 ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St4Lane

namespace St4LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 109#9 ++ x.rm ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end St4LanePost

end IsaWitness.Cycle.Proof.User.Faults
