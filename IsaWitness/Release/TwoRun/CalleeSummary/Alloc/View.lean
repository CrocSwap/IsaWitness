/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Inv
/-! Warm memory trajectory and exact store footprint. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.KitMem
open Push.Ent (wr le)
set_option autoImplicit false

def img (i : Nat) : BitVec 8 := (word (i / 4)).extractLsb' (8 * (i % 4)) 8
abbrev codeLen : Nat := 132

namespace Ent
variable (e : Ent)

def stores : List (BitVec 64 × Nat) :=
  [(e.sp - 32#64, 16), (e.sp - 16#64, 8), (e.tls + 32#64, 8),
    (e.base, 8), (e.pg + 8#64, 8), (e.pg + 16#64, 4), (e.base + 4#64, 2)]

def loads : List (BitVec 64 × Nat) :=
  [(e.tls + 32#64, 16), (e.slot, 8), (e.pg + 8#64, 8), (e.base, 8),
    (e.pg + 16#64, 4), (e.sp - 16#64, 8), (e.sp - 32#64, 16)]

def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0 => wr W (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29]))
  | 1 => wr W (e.sp - 16#64) 8 (le e.g0[19])
  | 14 => wr W (e.tls + 32#64) 8 (le (e.counter + 1#64))
  | 19 => wr W e.base 8 (le 0#64)
  | 20 => wr W (e.pg + 8#64) 8 (le e.next)
  | 22 => wr W (e.pg + 16#64) 4 (le (e.used + 1#32))
  | 23 => wr W (e.base + 4#64) 2 (le (e.size.setWidth 16))
  | _ => W

def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

end Ent

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
