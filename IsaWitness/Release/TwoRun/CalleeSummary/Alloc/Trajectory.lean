/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.Export.KitPie
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
set_option autoImplicit false

/-- Entry register file, thread pointer and load values for the warm trajectory. -/
structure Ent where
  g0 : Vector (BitVec 64) 31
  sp : BitVec 64
  tls : BitVec 64
  pair : BitVec 128
  pg : BitVec 64
  base : BitVec 64
  next : BitVec 64
  used : BitVec 32
  V : BitVec 64 → Option (BitVec 8)
  /-- The load base (D2440): the code runs at `KitPie.atB b entry`. -/
  b : BitVec 64

namespace Ent
variable (e : Ent)

abbrev size : BitVec 64 := (e.g0[0].setWidth 32).setWidth 64
abbrev rounded : BitVec 64 := (e.size + 7#64) &&& 0x1fffffff8#64
abbrev counter : BitVec 64 := e.pair.extractLsb' 0 64
abbrev heap : BitVec 64 := e.pair.extractLsb' 64 64
abbrev slot : BitVec 64 := e.heap + e.rounded + 0x118#64

def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 2 => g.setIfInBounds 29 (e.sp - 32#64)
  | 3 => g.setIfInBounds 8 e.tls
  | 4 => g.setIfInBounds 1 e.size
  | 5 => g.setIfInBounds 19 e.size
  | 6 => g.setIfInBounds 8 e.tls
  | 7 => g.setIfInBounds 9 (e.size + 7#64)
  | 8 => g.setIfInBounds 10 (e.tls + 32#64)
  | 9 => g.setIfInBounds 9 e.rounded
  | 10 => (g.setIfInBounds 11 e.counter).setIfInBounds 8 e.heap
  | 11 => g.setIfInBounds 9 (e.heap + e.rounded)
  | 12 => g.setIfInBounds 11 (e.counter + 1#64)
  | 13 => g.setIfInBounds 9 e.pg
  | 15 => g.setIfInBounds 0 e.base
  | 17 => g.setIfInBounds 8 e.next
  | 18 => g.setIfInBounds 10 (e.used.setWidth 64)
  | 21 => g.setIfInBounds 8 ((e.used + 1#32).setWidth 64)
  | 24 => g.setIfInBounds 19 e.g0[19]
  | 25 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _ => g

def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

def spAt (k : Nat) : BitVec 64 := if 1 ≤ k ∧ k ≤ 25 then e.sp - 32#64 else e.sp

/-- The run address of the entry at load base `b`. -/
abbrev pc0 : BitVec 64 := IsaWitness.Release.Export.KitPie.atB e.b entry

def pcAt (k : Nat) : BitVec 64 :=
  if k < warmLen then e.pc0 + BitVec.ofNat 64 (4 * k) else e.g0[30]

end Ent

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
