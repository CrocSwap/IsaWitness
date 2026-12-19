/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

@[expose] public section

/-! # User Lane L5A (`M3`): `StructureEncodingsMult` — multiple-structure load encodings (D1048) -/

open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

namespace Ld1Mult
structure Fields where
  q : BitVec 1
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3136#14 ++ x.opHigh ++ 1#1 ++ x.opLow ++ x.size ++ x.rn ++ x.rt
end Ld1Mult

namespace Ld2Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 50184#18 ++ x.size ++ x.rn ++ x.rt
end Ld2Mult

namespace Ld3Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 50180#18 ++ x.size ++ x.rn ++ x.rt
end Ld3Mult

namespace Ld4Mult
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 50176#18 ++ x.size ++ x.rn ++ x.rt
end Ld4Mult

namespace Ld1MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 102#9 ++ x.rm ++ x.opHigh ++ 1#1 ++ x.opLow ++ x.size ++ x.rn ++ x.rt
end Ld1MultPost

namespace Ld2MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 102#9 ++ x.rm ++ 8#4 ++ x.size ++ x.rn ++ x.rt
end Ld2MultPost

namespace Ld3MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 102#9 ++ x.rm ++ 4#4 ++ x.size ++ x.rn ++ x.rt
end Ld3MultPost

namespace Ld4MultPost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 102#9 ++ x.rm ++ 0#4 ++ x.size ++ x.rn ++ x.rt
end Ld4MultPost

end IsaWitness.Cycle.Proof.User.Lanes
