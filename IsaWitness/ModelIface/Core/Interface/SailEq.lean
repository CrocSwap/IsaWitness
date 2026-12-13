module
public import IsaWitness.ModelIface.Core.Interface.Vocab
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.SailEq ([F], D612)

Equations for the Sail runtime helpers that instruction proofs rewrite with, stated in plain
`BitVec` / `Int` / `EStateM` terms, so private code writes `simp only [SailEq.slice_eq, ...]`
instead of unfolding a model name (C9). Every equation here holds by `rfl`. The facts that
need a proof are fields of `SailLibLaws` (proved in Core's private part; Release discharges the
hypothesis).
-/
namespace IsaWitness.ModelIface.SailEq

theorem slice_eq {w : Nat} (x : BitVec w) (s l : Nat) :
    Sail.BitVec.slice x s l = x.extractLsb' s l := rfl
theorem extractLsb_eq {w : Nat} (x : BitVec w) (hi lo : Nat) :
    Sail.BitVec.extractLsb x hi lo = x.extractLsb hi lo := rfl
theorem zeroExtend_eq {w : Nat} (x : BitVec w) (w' : Nat) :
    Sail.BitVec.zeroExtend x w' = x.zeroExtend w' := rfl
theorem access_eq {w : Nat} (x : BitVec w) (i : Nat) :
    Sail.BitVec.access x i = BitVec.ofBool x[i]! := rfl
theorem length_eq {w : Nat} (x : BitVec w) : Sail.BitVec.length x = w := rfl
theorem updateSubrange'_eq {w : Nat} (x : BitVec w) (start len : Nat) (y : BitVec len) :
    Sail.BitVec.updateSubrange' x start len y =
      (~~~(((BitVec.allOnes len).zeroExtend w) <<< start) &&& x) ||| ((y.zeroExtend w) <<< start) :=
    rfl
theorem updateSubrange_eq {w : Nat} (x : BitVec w) (hi lo : Nat) (y : BitVec (hi - lo + 1)) :
    Sail.BitVec.updateSubrange x hi lo y = Sail.BitVec.updateSubrange' x lo _ y := rfl
theorem update_eq {m : Nat} (x : BitVec m) (n : Nat) (b : BitVec 1) :
    Sail.BitVec.update x n b = Sail.BitVec.updateSubrange' x n _ b := rfl
theorem assert_eq (p : Bool) (s : String) :
    ArmFull.assert p s = (if p then pure () else throw (.Assertion s) : ArmFull.SailM Unit) := rfl
theorem sailThrow_eq {α : Type} (e : ArmFull.exception) :
    (ArmFull.sailThrow e : ArmFull.SailM α) = EStateM.throw (.User e) := rfl

/-- The Sail runtime facts that are not definitional. -/
structure SailLibLaws : Prop where
  castWidth_eq : ∀ {n : Nat} (x : BitVec n), Sail.BitVec.castWidth (m := n) x = x
  toNatChecked_of_nonneg : ∀ (n : Int), 0 ≤ n → Sail.Int.toNatChecked n = n.toNat
  join1_eq : ∀ xs : List (BitVec 1),
    Sail.BitVec.join1 xs = BitVec.ofNat xs.length (BitVec.ofBoolListBE (xs.map fun x => x[0])).toNat

end IsaWitness.ModelIface.SailEq
