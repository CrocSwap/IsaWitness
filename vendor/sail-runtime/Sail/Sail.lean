/-
Sail and the Sail architecture models here, comprising all files and
directories except the ASL-derived Sail code in the aarch64 directory,
the logo in the etc/logo/ directory (by Jean Pichon, under CC0), and
various exceptions detailed in THIRD_PARTY_FILES.md are subject to the
BSD two-clause licence below.

The ASL derived parts of the ARMv8.3 specification in
aarch64/no_vector and aarch64/full are copyright ARM Ltd.

This work was partially supported by EPSRC grant EP/K008528/1
REMS: Rigorous Engineering for Mainstream Systems, an ARM iCASE award,
EPSRC IAA KTF funding, and donations from Arm. This project has
received funding from the European Research Council (ERC) under the
European Union’s Horizon 2020 research and innovation programme (grant
agreement No 789108, ELVER).

This software was developed by SRI International and the University of
Cambridge Computer Laboratory (Department of Computer Science and
Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")
and FA8750-10-C-0237 ("CTSRD").

-----

Sail

Copyright (c) 2013-2025
  Kathyrn Gray
  Shaked Flur
  Stephen Kell
  Gabriel Kerneis
  Robert Norton-Wright
  Christopher Pulte
  Peter Sewell
  Alasdair Armstrong
  Brian Campbell
  Thomas Bauereiss
  Anthony Fox
  Jon French
  Dominic Mulligan
  Stephen Kell
  Mark Wassell
  Alastair Reid (Arm Ltd)

All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in
   the documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF
USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
SUCH DAMAGE.
-/

module

public import Sail.ConcurrencyInterfaceV1

@[expose] public section

namespace Sail

def print_int : String → Int → Unit := fun _ _ => ()

def prerr_int : String → Int → Unit := fun _ _ => ()

def prerr_bits: String → BitVec n → Unit := fun _ _ => ()

def print_endline : String → Unit := fun _  => ()

def prerr_endline : String → Unit := fun _ => ()

def print : String → Unit := fun _ => ()

def prerr : String → Unit := fun _ => ()

end Sail

abbrev ExceptM α := ExceptT α Id

def ExceptM.run (m : ExceptM α α) : α :=
  match (ExceptT.run m) with
    | .error e => e
    | .ok e => e

namespace Sail.ConcurrencyInterfaceV1

def main_of_sail_main [Arch] (initialState : SequentialState Regs trivialChoiceSource)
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

namespace Sail.LossyInt

scoped instance instCoeTIntToNat : CoeT Int x Nat where
  coe := x.toNat

end Sail.LossyInt

namespace Sail.LossyWidth

scoped instance instCoeTBitVecSetWidth : CoeT (BitVec n) x (BitVec m) where
  coe := x.setWidth m

scoped instance instCoeTVectorBitVecSetWidth : CoeT (Vector (BitVec n₁) m) x (Vector (BitVec n₂) m) where
  coe := x.map fun (bv : BitVec n₁) => bv.setWidth n₂

end Sail.LossyWidth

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

instance {α α' β : Type u} (x : α × β) [CoeT α x.1 α'] : CoeT (α × β) x (α' × β) where
  coe := (x.1, x.2)

instance {α α' β : Type u} (x : β × α) [CoeT α x.2 α'] : CoeT (β × α) x (β × α') where
  coe := (x.1, x.2)

instance {α α' β β' : Type u} (x : α × β) [CoeT α x.1 α'] [CoeT β x.2 β'] : CoeT (α × β) x (α' × β') where
  coe := (x.1, x.2)

instance {α α' : Type u} [∀ x, CoeT α x α'] (xs : List α) : CoeT (List α) xs (List α') where
  coe := List.map (α := α) (β := α') (fun x => x) xs

instance [GetElem? coll Nat elem valid] : GetElem? coll Int elem (λ c i ↦ valid c i.toNat) where
  getElem c i h := c[i.toNat]'h
  getElem? c i := c[i.toNat]?

instance : HPow Int Int Int where
  hPow x n := x ^ n.toNat

infixl:65 " +++ " => HAppend.hAppend

infixl:65 " +i "   => fun (x y : Int) => x + y
infixl:65 " -i "   => fun (x y : Int) => x - y
infixl:65 " ^i "   => fun (x y : Int) => x ^ y
infixl:65 " *i "   => fun (x y : Int) => x * y

notation:50 x "≤b" y => decide (x ≤ y)
notation:50 x "<b" y => decide (x < y)
notation:50 x "≥b" y => decide (x ≥ y)
notation:50 x ">b" y => decide (x > y)

-- for termination measures, since they're almost always `Int`s but not always
abbrev Nat.toNat (x : Nat) := x

set_option grind.warning false
macro_rules | `(tactic| decreasing_trivial) => `(tactic|
  first
  | grind
  | decide)

-- This lemma replaces `bif` by `if` in functions when Lean is trying to prove
-- termination.
@[wf_preprocess]
theorem cond_eq_ite (b : Bool) (x y : α) : cond b x y = ite b x y := by cases b <;> rfl
