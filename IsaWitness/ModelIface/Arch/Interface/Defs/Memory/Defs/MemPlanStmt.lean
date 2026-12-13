/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Mem
noncomputable def readAt? (s : State) (x : BitVec 64) (aligned : Bool) : Option (Nat × Option
    LeafUpdate) := do
  let c ← cfgAt s x
  okResult (translate c (memOf s)
      { fetch := false, read := true, write := false, aligned := aligned } x)

/-- Per-byte read plan (the read analogue of `writePlan`). -/
noncomputable def readPlan (s : State) (va : BitVec 64) (n : Nat) : Option (List (Nat × Option
    LeafUpdate)) :=
  (List.range n).mapM fun i => readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)

/-- Memory after the leaf updates of the first `k` plan entries. -/
noncomputable def planUpd (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap
    Nat (BitVec 8)) (k : Nat) :
    Std.ExtHashMap Nat (BitVec 8) :=
  (plan.take k).foldl (fun m p => applyUpdate ee m p.2) m

/-- Byte `i` a load returns: memory at its PA after the updates of bytes `0..i`. -/
noncomputable def planByte (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap
    Nat (BitVec 8)) (i : Nat) :
    BitVec 8 :=
  (planUpd ee plan m (i + 1)).getD (plan.getD i (0, none)).1 0

/-- The common side conditions of a plan: no MMIO, no wrap, no store/read byte in a walked
descriptor.
(AMENDMENT (signed by Doug 2026-12-10): the no-wrap bound is `p.1 + 1 ≤ 2 ^ 56`.) -/
def PlanOk (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (plan : List (Nat ×
    Option LeafUpdate)) :
    Prop :=
  (∀ p ∈ plan, isMMIO p.1 = false) ∧ (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) ∧
  (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
    ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
      ∀ p ∈ plan, p.1 ≠ a + j)

end IsaWitness.Std.Mem.Store
