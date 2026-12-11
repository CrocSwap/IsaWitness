/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Inventory.Defs

/-! # Form enumeration (definitions)

`DecidableEq` for the generated `Form` inventory and the list of all forms in constructor order.
Membership (`Form.mem_all`) is in `IsaWitness.Std.Base.Inventory.Enum`. Replaces the quadratic
`cases f <;> simp [allForms]` proofs (ct-1, 2026-12-11). -/

@[expose] public section

namespace IsaWitness.Std

deriving instance DecidableEq for Form

/-- Number of inventory forms (matches the generated inventory). -/
def Form.count : Nat := 786

/-- Every form, in constructor order. -/
def Form.all : List Form := (List.range Form.count).map Form.ofNat

end IsaWitness.Std
