/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.Form
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Release.Observed
set_option autoImplicit false
@[expose] public section

/-- Arm DDI 0487M.c D1.4.1.4 RTNVSL, synchronous Data Abort and Watchpoint.
Values may vary only in the declared destinations. This is a projection.
A separate provenance obligation rules out privileged data disclosure. -/
structure Mask where
  xs : List Nat := []
  vs : List (Fin 32) := []

def Mask.allows (m : Mask) (a b : UserRegs) : Prop :=
  {a with gpr := b.gpr, vlow := b.vlow} = b ∧
    (∀ j : Fin 31, j.val ∉ m.xs → a.gpr j = b.gpr j) ∧
    ∀ j, j ∉ m.vs → a.vlow j = b.vlow j

def Mask.assign (m : Mask) (a : UserRegs) (x : Fin 31 → BitVec 64)
    (v : Fin 32 → BitVec 128) : UserRegs :=
  {a with gpr := fun j => if j.val ∈ m.xs then x j else a.gpr j
          vlow := fun j => if j ∈ m.vs then v j else a.vlow j}

inductive Kind where
  | scalar | indexed | literal | pair | eight | rmw | restored
  | vector | vectorPair | structureLoad
  deriving DecidableEq

def field (w : BitVec 32) (n : Nat) : Fin 32 :=
  ⟨(w.extractLsb' n 5).toNat, (w.extractLsb' n 5).isLt⟩

def gprs (dst kept : List Nat) : Mask :=
  {xs := dst.filter fun x => x < 31 && !kept.contains x}

/-- Decode the operand fields of the already selected form. Alias checks
use register indices, including an atomic source and a register offset. -/
def operands (k : Kind) (w : BitVec 32) (structureOrder : List (Fin 32)) : Mask :=
  let t := field w 0
  let n := field w 5
  let t2 := field w 10
  let m := field w 16
  match k with
  | .scalar => gprs [t.val] [n.val]
  | .indexed | .rmw => gprs [t.val] [n.val,m.val]
  | .literal => gprs [t.val] []
  | .pair => gprs [t.val,t2.val] [n.val]
  | .eight => gprs ((List.range 8).map fun j => t.val+j) [n.val]
  | .restored => {}
  | .vector => {vs := [t]}
  | .vectorPair => {vs := [t,t2]}
  | .structureLoad => {vs := structureOrder}

end
end IsaWitness.Release.Observed
