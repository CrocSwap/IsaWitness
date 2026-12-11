module
public import IsaWitness.Std.Arch.Translate.Defs.PropsAddr

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.PropsUpd` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.PropsUpd`). -/

@[expose] public section

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- Memory after writing the 8 bytes of `v` at `A`, as `UpdateIdempotent` writes them. -/
def writeDesc (m : PhysMem) (ee : Bool) (A : Nat) (v : BitVec 64) : PhysMem := fun x =>
  if A ≤ x ∧ x < A + 8 then BitVec.ofNat 8 (v.toNat >>> (8 * (if ee then 7 - (x - A) else x - A))) else m x

/-- Two descriptors agreeing on every bit but AF (10) and AP[2] (7). -/
def FlagsOnly (d d' : BitVec 64) : Prop := ∀ k, k ≠ 7 → k ≠ 10 → d'.toNat.testBit k = d.toNat.testBit k

/-- The descriptor value `leafUpdate` writes. -/
def updVal (d : BitVec 64) (af db : Bool) : BitVec 64 :=
  let n1 := if af then d ||| (1#64 <<< 10) else d
  if db then n1 &&& ~~~(1#64 <<< 7) else n1

end IsaWitness.Std.Translate
