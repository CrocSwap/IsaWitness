/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

@[expose] public noncomputable section

namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- **L2 data.** Cache geometry from the machine profile: a cache's set choice depends only on the
    line address.
Any finer coarsening is conservative (the observer then sees more), so `setOf` may be the line index
    itself when
the set count is not measured. -/
structure CacheGeometry where
  lineBits : Nat
  setOf : Nat → Nat
  /-- The set of a byte is the set of its line's base address. -/
  line_only : ∀ pa, setOf pa = setOf ((pa >>> lineBits) <<< lineBits)

end IsaWitness.Std.Leak
