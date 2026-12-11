module
public import IsaWitness.Std.Arch.Memory.Defs.StoreProof

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StorePair` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StorePair`). -/

@[expose] public section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- The memory-level conclusion of a pair store's single translation (AMENDMENT (signed by Doug 2026-12-10): tags are unchanged,
`s'.tags = s.tags`). -/
def PairPost (s : State) (r : Result) (ee : Bool) (n : Nat) (v : BitVec (8 * n)) (s' : State) : Prop :=
  ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
    s'.mem = storeBytes (applyUpdate ee s.mem alt.update) pa v ∧
    s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧
    s'.tags = s.tags

end IsaWitness.Std.Mem.Store
