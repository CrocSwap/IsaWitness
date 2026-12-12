/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.BoundPolicy
public import IsaWitness.Std.Cycle.RegistryV2.Sve.CntbFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.CntbProgram
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Census
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Word

namespace IsaWitness.Std.RegistryV2.Delta.Cntb
set_option autoImplicit false
public section

local notation "Pin" => "bc9ef94fdf64eb659ba16ac8b5698a121f7bdb59"
local notation "Slot" => (Key.mk "__DecodeA64_SVE" "decode_CNTB_R_S__" : Key Pin)
local notation "Payload" => (Entry.mk Sve.cntb Sve.cntbProgram : Entry Slot)
local notation "Facts" => ClassFacts (localPolicy Sve.census Sve.draws Sve.encProgs)

variable {R : Type} {base : Snapshot (fun k : Key Pin => Entry k) R}

/-- This applies only to a fresh or explicitly excluded slot. A replacement
needs separate justification. The model, group and source root are fixed. -/
theorem register (old : Census base Facts) (fresh : lookup base Slot = none) :
    Census (put base Slot (.enabled Payload)) Facts ∧
    lookup (put base Slot (.enabled Payload)) Slot = some Payload ∧
    ∀ k e, lookup base k = some e →
      lookup (put base Slot (.enabled Payload)) k = some e := by
  refine ⟨old.register Slot Payload Sve.cntbFacts, lookup_iff.mpr (put_here _ _ _), ?_⟩
  intro k e hit
  have ne : Slot ≠ k := by
    intro eq
    subst k
    rw [fresh] at hit
    cases hit
  rw [lookup_elsewhere ne]
  exact hit

/-- Full-word result for the concrete descriptor. Coverage and retry remain
separate obligations at assembly. -/
theorem run_word {w : BitVec 32} {s : State} (entry : WordEntry Payload w s) :
    WordResult Payload w s :=
  wordResult Sve.cntbFacts entry

end
end IsaWitness.Std.RegistryV2.Delta.Cntb
