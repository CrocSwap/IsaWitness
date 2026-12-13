/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.PropsUpd` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000
/-- Memory after writing the 8 bytes of `v` at `A`, as `UpdateIdempotent` writes them. -/
def writeDesc (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) : PhysMem := fun x =>
  if A ≤ x ∧ x < A + 8 then BitVec.ofNat 8 (v.toNat >>> (8 * (if ee then 7 - (x - A) else x - A)))
      else m x

end IsaWitness.Std.Translate
