/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreCross

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.PlanLocality` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.PlanLocality`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- A store with a verified plan preserves the byte view outside its data and leaf effects. -/
def StorePlanLocality : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataStoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    writePlan s va n = some plan → PlanOk s va acc n plan →
    runVal (BigEndian acc.acctype) s = some false →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ t, Mem_set__2 va n acc pair hi v s = .ok () t ∧
      ∀ x, cfgAt s x = some c →
        (∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, ∀ p ∈ plan, p.1 ≠ a + i) →
        (∀ pa, el0ReadPA? s x = some pa →
          (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) →
        el0ReadByte? t x = el0ReadByte? s x ∧ el0ReadPA? t x = el0ReadPA? s x ∧
          (el0Write? t x).map Prod.fst = (el0Write? s x).map Prod.fst

end IsaWitness.Std.Mem.Store
