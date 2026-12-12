module public import Sail.Attr
public import Sail.ArchSem
public import Sail.ArchSemSequential
public import Sail.ConcurrencyInterfaceV1 set_option backward.proofsInPublic true @[expose] public section

namespace Sail

/- The Units are placeholders for a future implementation of the state monad some Sail functions use. -/
def print_int : String → Int → Unit := fun _ _ => ()
def prerr_int : String → Int → Unit := fun _ _ => ()
def prerr_bits: String → BitVec n → Unit := fun _ _ => ()
def print_endline : String → Unit := fun _  => ()
def prerr_endline : String → Unit := fun _ => ()
def print : String → Unit := fun _ => ()
def prerr : String → Unit := fun _ => ()

end Sail

/-
The lean backend wants to import this (as of Mar 2026) so I'll
let it even though its not used any more. TODO: update the backend.
-/
namespace PreSail
end PreSail

abbrev ExceptM α := ExceptT α Id

def ExceptM.run (m : ExceptM α α) : α :=
  match (ExceptT.run m) with
    | .error e => e
    | .ok e => e

namespace Sail.ConcurrencyInterfaceV1

open _root_.Sail.ConcurrencyInterfaceV1.PreSail

variable {Regs : Type} [Arch]

def main_of_sail_main (initialState : SequentialState Regs trivialChoiceSource)
    (main : Unit → PreSailM Regs trivialChoiceSource ue Unit) : IO UInt32 := do
  let res := main () |>.run initialState
  match res with
  | .ok _ s => do
    for m in s.sailOutput do
      IO.print m
    return 0
  | .error e s => do
    for m in s.sailOutput do
      IO.print m
    IO.eprintln s!"Error while running the sail program!: {e.print}"
    return 1

end Sail.ConcurrencyInterfaceV1

def whileFuelM {α} [Monad m] (fuel : Nat) (cond : α → m Bool) (init : α) (f : α → m α)  :=
  let rec go x n := do
    match n with
    | 0 => pure x
    | n+1 =>
      if ←cond x then go (←f x) n else pure x
  go init fuel

def untilFuelM {α} [Monad m] (fuel : Nat) (cond : α → m Bool) (init : α) (f : α → m α)  :=
  let rec go x n := do
    match n with
    | 0 => pure x
    | n+1 =>
      let x ← f x
      if ←cond x then pure x else go x n
  go init fuel


/- L1 / C13: importing Sail never clamps an Int into Nat implicitly.
   Legacy callers must opt in explicitly; generated code uses checked conversions. -/
namespace Sail.LossyInt

scoped instance instCoeTIntToNat : CoeT Int x Nat where
  coe := x.toNat

end Sail.LossyInt

/-! L5 / C13: lossy width coercions are NOT in scope for generated model code (`open Sail` does not
enable them), so a width mismatch between generated terms is a type error instead of a silent
`setWidth` (which masked S22: `BitVec (31 - (0 - 1))` = `BitVec 31` truncating a 32-bit value).
Code that really wants implicit resizing opts in with `open scoped Sail.LossyWidth`. -/
namespace Sail.LossyWidth

scoped instance instCoeTBitVecSetWidth : CoeT (BitVec n) x (BitVec m) where
  coe := x.setWidth m

scoped instance instCoeTVectorBitVecSetWidth : CoeT (Vector (BitVec n₁) m) x (Vector (BitVec n₂) m) where
  coe := x.map fun (bv : BitVec n₁) => bv.setWidth n₂

end Sail.LossyWidth

instance {α α' β : Type u} (x : α × β) [CoeT α x.1 α'] : CoeT (α × β) x (α' × β) where
  coe := (x.1, x.2)

instance {α α' β : Type u} (x : β × α) [CoeT α x.2 α'] : CoeT (β × α) x (β × α') where
  coe := (x.1, x.2)

instance {α α' β β' : Type u} (x : α × β) [CoeT α x.1 α'] [CoeT β x.2 β'] : CoeT (α × β) x (α' × β') where
  coe := (x.1, x.2)

instance {α α' : Type u} [∀ x, CoeT α x α'] (xs : List α) : CoeT (List α) xs (List α') where
  coe := List.map (α := α) (β := α') (fun x => x) xs

/-! L5 / C13: mixed-width bitvector operators (second operand resized to the first operand's width)
are likewise opt-in (`open scoped Sail.MixedWidth`), not in scope for generated model code: Sail's
`add_bits` etc. require equal widths, so a mixed-width operation in generated code is a bug. -/
namespace Sail.MixedWidth

scoped instance (priority := low) instHAddBitVecMixed : HAdd (BitVec n) (BitVec m) (BitVec n) where
  hAdd x y := x + y.setWidth n

scoped instance (priority := low) instHSubBitVecMixed : HSub (BitVec n) (BitVec m) (BitVec n) where
  hSub x y := x - y.setWidth n

scoped instance (priority := low) instHAndBitVecMixed : HAnd (BitVec n) (BitVec m) (BitVec n) where
  hAnd x y := x &&& y.setWidth n

scoped instance (priority := low) instHOrBitVecMixed : HOr (BitVec n) (BitVec m) (BitVec n) where
  hOr x y := x ||| y.setWidth n

scoped instance (priority := low) instHXorBitVecMixed : HXor (BitVec n) (BitVec m) (BitVec n) where
  hXor x y := x ^^^ y.setWidth n

end Sail.MixedWidth

instance [GetElem? coll Nat elem valid] : GetElem? coll Int elem (λ c i ↦ valid c i.toNat) where
  getElem c i h := c[i.toNat]'h
  getElem? c i := c[i.toNat]?

instance : HPow Int Int Int where
  hPow x n := x ^ n.toNat
meta section
infixl:65 " +i "   => fun (x y : Int) => x + y
infixl:65 " -i "   => fun (x y : Int) => x - y
infixl:65 " ^i "   => fun (x y : Int) => x ^ y
infixl:65 " *i "   => fun (x y : Int) => x * y

notation:50 x "≤b" y => decide (x ≤ y)
notation:50 x "<b" y => decide (x < y)
notation:50 x "≥b" y => decide (x ≥ y)
notation:50 x ">b" y => decide (x > y)
end
-- for termination measures, since they're almost always `Int`s but not always
abbrev Nat.toNat (x : Nat) := x

set_option grind.warning false meta section
macro_rules | `(tactic| decreasing_trivial) => `(tactic|
  first
  | grind
  | decide)
end
-- This lemma replaces `bif` by `if` in functions when Lean is trying to prove
-- termination.
@[wf_preprocess]
theorem cond_eq_ite (b : Bool) (x y : α) : cond b x y = ite b x y := by cases b <;> rfl
