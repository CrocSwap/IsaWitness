module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! [F] definitions of `Memory/Defs/StorePair` cited by ArchFacts (D694). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem.Store

/-- The memory-level conclusion of a pair store's single translation (AMENDMENT (signed by Doug
2026-12-10): tags are unchanged,
`s'.tags = s.tags`). -/
def PairPost (s : State) (r : Result) (ee : Bool) (n : Nat) (v : BitVec (8 * n)) (s' : State) : Prop
    :=
  ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
    s'.mem = storeBytes (applyUpdate ee s.mem alt.update) pa v ∧
    s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧
    s'.tags = s.tags

end IsaWitness.Std.Mem.Store
