/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.PropsWalk` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 200000
/-- The fault alternatives of a leaf, as `translate` builds them. -/
def fAlts (level a : Nat) (d : BitVec 64) (afw dbw : Bool) (k : FaultKind) : List Alt :=
  (if afw then [false, true] else [false]).flatMap fun af =>
    (if k == .alignment && dbw then [false, true] else [false]).map fun db =>
      { outcome := .fault k level, update := leafUpdate a d af db }

/-- The successful alternative of a leaf, as `translate` builds it. -/
def okAltOf (c : Cfg) (acc : Access) (va : BitVec 64) (level a : Nat) (d : BitVec 64) (dbw : Bool) :
    Alt :=
  { outcome := .ok (c.outputAddr level (c.leafBase level d.toNat) d.toNat va) (c.attrs acc d.toNat)
      (d.toNat.testBit 11) (d.toNat.testBit 50),
    update := leafUpdate a d c.ha dbw }

end IsaWitness.Std.Translate
