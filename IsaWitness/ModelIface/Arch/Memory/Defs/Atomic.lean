/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreProof

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.Atomic` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.Atomic`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store.Atomic



-- The independent operation table and the frozen Sail matcher have identical branches.

/-- Contents and effect order for the model's successful, naturally aligned atomic path. -/
def AtomicPost {n : Nat} (c : Cfg) (va : BitVec 64) (acc : AccessDescriptor)
    (compare operand : BitVec (8 * n)) (s : State) (old : BitVec (8 * n)) (t : State) : Prop :=
  let walk := translate c (memOf s) (accessOf acc true) va
  ∃ alt ∈ walk.alts, ∃ pa attrs ng gp,
    alt.outcome = .ok pa attrs ng gp ∧
    (∀ i < n, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some (old.extractLsb' (8 * i) 8))
        ∧
    t.mem = (if (result acc.modop old compare operand).1 then applyUpdate c.ee s.mem alt.update else
      storeBytes (applyUpdate c.ee s.mem alt.update) pa (result acc.modop old compare operand).2) ∧
    t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
    ∃ evs, t.events.toList = s.events.toList ++ evs ∧
      memAccesses evs = accessesOf walk alt.update ++
        ((false, pa, n) :: (if (result acc.modop old compare operand).1 then [] else
            [(true, pa, n)]))


end IsaWitness.Std.Mem.Store.Atomic
