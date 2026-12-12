/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Write
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem updateP_frames (i : Fin 16) (value : BitVec 256) :
    Footprint.Frames [(.p i : Loc)] (updateP i value) := by
  intro r
  simp only [Footprint.restore, List.foldl, Loc.copy, updateP]
  congr 1
  apply Vector.ext
  intro n hn
  by_cases he : n = i.val <;> simp [he]

theorem vectorUpdateP (p : Vector (BitVec 256) 16) (i : Fin 16) (v : BitVec 256) :
    vectorUpdate p i.val v = p.set i v := by
  simp [vectorUpdate, Vector.set!, Array.setIfInBounds, Array.set]

end IsaWitness.Std.Forms.Sve.Write
end
