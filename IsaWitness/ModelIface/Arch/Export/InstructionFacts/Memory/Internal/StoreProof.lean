/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof

public section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
namespace ReadPost
export _root_.IsaWitness.Std.Mem.Store.ReadPost (before)
end ReadPost
export _root_.IsaWitness.Std.Mem.Store.Runs (ofOk)
export _root_.IsaWitness.Std.Mem.Store.StoreAcc (be)
namespace StorePost
export _root_.IsaWitness.Std.Mem.Store.StorePost (before)
end StorePost
export _root_.IsaWitness.Std.Mem.Store (extractLsb'_castWidth)
export _root_.IsaWitness.Std.Mem.Store (isAligned1_of)
export _root_.IsaWitness.Std.Mem.Store (lane_toNat)
export _root_.IsaWitness.Std.Mem.Store (memRead_run)
export _root_.IsaWitness.Std.Mem.Store (translateLane)
end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
