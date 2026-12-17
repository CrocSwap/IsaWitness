/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.AllocationEffects
/-! The four stores at warm indices 19, 20, 22 and 23, in execution order. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc

def bodyMap (m : ByteMap) (pg base next : BitVec 64) (used : BitVec 32)
    (size : BitVec 16) : ByteMap :=
  writeLE (writeLE (writeLE (writeLE m base 8 0#64)
    (pg + 8#64) 8 next) (pg + 16#64) 4 (used + 1#32)) (base + 4#64) 2 size

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
