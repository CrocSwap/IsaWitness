/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedCore

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.WordImage
open IsaWitness.ModelIface.Model IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Translate ArmFull ArmFull.Functions
set_option autoImplicit false

def fillRange (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  (List.range n).foldl (fun acc i => acc.insert (base + i) v) m

def baseMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillRange 0x20000 4096 0#8 (fillRange 0 0x4000 0#8 ∅)

def baseLookup (x : Nat) : Option (BitVec 8) :=
  if x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) then some 0#8 else none

def descs (u : BitVec 32) : List (Nat × BitVec 64) :=
  [(0, 0x1003), (0x1000, 0x2003), (0x2000, 0x3003), (0x3000, 0x20743),
    (0x20000, u.zeroExtend 64)]

def bytes (p : Nat × BitVec 64) : List (Nat × BitVec 8) :=
  (List.range 8).map fun i => (p.1 + i, p.2.extractLsb' (8 * i) 8)

def image (u : BitVec 32) := (descs u).flatMap bytes

def lookup (u : BitVec 32) (x : Nat) : Option (BitVec 8) :=
  (image u).foldl (fun v p => if p.1 = x then some p.2 else v) (baseLookup x)

def setup (r : Regs) : Regs :=
  let a := Register.CPTR_EL3.set (_update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get r) 1#1) r
  let b := Register.CPTR_EL2.set (_update_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get a) 3#2) a
  Register.SEE.set (-1) { b with gpr := b.gpr.set 0 0, _P := b._P.set 0 1, _Z := b._Z.set 0 123 }

def st (u : BitVec 32) : State :=
  let s := vheWitness (-1)
  { s with regs := setup s.regs, mem := (image u).foldl (fun m p => m.insert p.1 p.2) baseMem }

end IsaWitness.Std.SveV1.WordImage
