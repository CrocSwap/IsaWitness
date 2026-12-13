/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Fetch.FetchLocal` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false
/-- A physical byte is outside the eight-byte store of the successful translation. -/
def OutsideLeafWrite (update : Option LeafUpdate) (pa : Nat) : Prop :=
  ∀ u, update = some u → ∀ i < 8, u.addr + i ≠ pa

/-- The read translation at `va` does not consult the fetch's leaf store, and its data byte
also lies outside that store. This is a pointwise witness and can be quantified over a virtual
region. -/
def FetchReadLocal (s : State) (va : BitVec 64) (update : Option LeafUpdate) : Prop :=
  ∀ c, cfgAt s va = some c →
    let r := translate c (memOf s) { fetch := false, read := true, write := false, aligned := true }
        va
    (∀ a ∈ r.reads, ∀ i < 8, OutsideLeafWrite update (a + i)) ∧
    (∀ pa u, okResult r = some (pa, u) → OutsideLeafWrite update pa)

end IsaWitness.Std.UserView
