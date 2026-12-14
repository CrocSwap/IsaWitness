/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Decode.SveV1
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- D360 libc inventory. A supplied word does not assert a successful fetch. -/
def sites : List (Nat × BitVec 32 × DeltaKey) :=
  [(0xa1b8c, 0x0420e3e6#32, .cntb),
   (0xa1b98, 0x25221fe0#32, .whilelo),
   (0xa1b9c, 0x25221cc1#32, .whilelo),
   (0xa1ba0, 0xa400a020#32, .ld1bBi),
   (0xa1ba4, 0xa401a421#32, .ld1bBi),
   (0xa1ba8, 0xe400e000#32, .st1bBi),
   (0xa1bac, 0xe401e401#32, .st1bBi),
   (0xa1c8c, 0x0420e3e6#32, .cntb),
   (0xa1c98, 0x25221fe0#32, .whilelo),
   (0xa1c9c, 0x25221cc1#32, .whilelo),
   (0xa1ca0, 0xa400a020#32, .ld1bBi),
   (0xa1ca4, 0xa401a421#32, .ld1bBi),
   (0xa1ca8, 0xe400e000#32, .st1bBi),
   (0xa1cac, 0xe401e401#32, .st1bBi)]

theorem selectedAt {pc : Nat} {w : BitVec 32} {k : DeltaKey} (site : (pc, w, k) ∈ sites) :
    select w (some (-1)) = some (.extra k) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  all_goals rfl

theorem bindingAt {pc : Nat} {w : BitVec 32} {k : DeltaKey} (site : (pc, w, k) ∈ sites) :
    IsaWitness.ModelIface.Decode.Binding w k.desc.see (handler w k) :=
  routes k w (maskOfSelection (selectedAt site))

theorem wordAt {bytes : BytePrograms} (mem : ByteFacts (inventory bytes))
    {pc : Nat} {w : BitVec 32} {k : DeltaKey} (site : (pc, w, k) ∈ sites)
    {s : State} (ready : Ready k s) : WordResult (inventory bytes k) w s :=
  wordOfSelection (registerFacts bytes) mem (selectedAt site) ready

end IsaWitness.Std.SveV1.Libc
