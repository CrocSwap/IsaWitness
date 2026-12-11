module
public import IsaWitness.Std.Arch.Translate.Internal.Props

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.PropsWalk` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.PropsWalk`). -/

@[expose] public section

namespace IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The fault alternatives of a leaf, as `translate` builds them. -/
def fAlts (level a : Nat) (d : BitVec 64) (afw dbw : Bool) (k : FaultKind) : List Alt :=
  (if afw then [false, true] else [false]).flatMap fun af =>
    (if k == .alignment && dbw then [false, true] else [false]).map fun db =>
      { outcome := .fault k level, update := leafUpdate a d af db }

/-- The successful alternative of a leaf, as `translate` builds it. -/
def okAltOf (c : Cfg) (acc : Access) (va : BitVec 64) (level a : Nat) (d : BitVec 64) (dbw : Bool) : Alt :=
  { outcome := .ok (c.outputAddr level (c.leafBase level d.toNat) d.toNat va) (c.attrs acc d.toNat)
      (d.toNat.testBit 11) (d.toNat.testBit 50),
    update := leafUpdate a d c.ha dbw }

end IsaWitness.Std.Translate
