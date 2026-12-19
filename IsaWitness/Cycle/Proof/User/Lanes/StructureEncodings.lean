/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

@[expose] public section

/-! # User Lane L5A (`M3`): `StructureEncodings` — single-structure load field encodings (D1048) -/

open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

namespace Ld1Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3392#14 ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld1Lane

namespace Ld1LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 110#9 ++ x.rm ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld1LanePost

namespace Ld1Replicate
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 54284#18 ++ x.size ++ x.rn ++ x.rt
end Ld1Replicate

namespace Ld1ReplicatePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 110#9 ++ x.rm ++ 12#4 ++ x.size ++ x.rn ++ x.rt
end Ld1ReplicatePost

namespace Ld2Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3424#14 ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld2Lane

namespace Ld2LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 111#9 ++ x.rm ++ x.scale ++ 0#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld2LanePost

namespace Ld2Replicate
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 54796#18 ++ x.size ++ x.rn ++ x.rt
end Ld2Replicate

namespace Ld2ReplicatePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 111#9 ++ x.rm ++ 12#4 ++ x.size ++ x.rn ++ x.rt
end Ld2ReplicatePost

namespace Ld3Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3392#14 ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld3Lane

namespace Ld3LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 110#9 ++ x.rm ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld3LanePost

namespace Ld3Replicate
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 54286#18 ++ x.size ++ x.rn ++ x.rt
end Ld3Replicate

namespace Ld3ReplicatePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 110#9 ++ x.rm ++ 14#4 ++ x.size ++ x.rn ++ x.rt
end Ld3ReplicatePost

namespace Ld4Lane
structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 3424#14 ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld4Lane

namespace Ld4LanePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 111#9 ++ x.rm ++ x.scale ++ 1#1 ++ x.s ++ x.size ++ x.rn ++ x.rt
end Ld4LanePost

namespace Ld4Replicate
structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 54798#18 ++ x.size ++ x.rn ++ x.rt
end Ld4Replicate

namespace Ld4ReplicatePost
structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  0#1 ++ x.q ++ 111#9 ++ x.rm ++ 14#4 ++ x.size ++ x.rn ++ x.rt
end Ld4ReplicatePost

end IsaWitness.Cycle.Proof.User.Lanes
