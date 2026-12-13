/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

/-! # The memory fault cut (D369, definitions only)

`MemFaultCut s t L n Wr` describes a run from `s` to `t` that performed the first `n` bytes of the
    flat, chronological
access list `L` (`accBytes`):
- the events only grow;
- the explicit data bytes of the run are exactly (as a set) the first `n` access bytes;
- `Wr` lists the committed writes `(VA, value)` in order, one per write byte of that prefix;
- every EL0-readable byte afterwards holds the value of its last committed write, or its old value
    if none.

The view is virtual (`el0ReadByte?`), so translation-table AF / dirty updates made by the walks are
    absorbed. A
successful access is a `MemDoneCut` (`n` = full length; a read has `Wr = []`). An abort
    (`Error_ExceptionTaken`) is a
`MemAbortCut` (`n` < full length). The two are separate: an abort is never inferred from an access
    log. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false

@[expose] public section

/-- The virtual addresses of the write bytes, in order. -/
def writeVAs (bs : List VByte) : List (Option Nat) :=
  bs.filterMap fun b => if b.1 then some b.2 else none

/-- The value of the last committed write at `q`, if any. -/
def lastWrite (Wr : List (BitVec 64 × BitVec 8)) (q : BitVec 64) : Option (BitVec 8) :=
  (Wr.reverse.find? fun w => w.1 == q).map (·.2)

/-- A run from `s` to `t` performed exactly the first `n` bytes of `L` and committed the writes
    `Wr`, in order. -/
structure MemFaultCut (s t : State) (L : List (Bool × BitVec 64 × Nat)) (n : Nat)
    (Wr : List (BitVec 64 × BitVec 8)) : Prop where
  events : EventsPrefix s t
  len : n ≤ (accBytes L).length
  bytes : ∀ b, b ∈ runBytes s t ↔ b ∈ (accBytes L).take n
  order : Wr.map (fun w => some w.1.toNat) = writeVAs ((accBytes L).take n)
  frame : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b, el0ReadByte? t q = some b →
    match lastWrite Wr q with
    | some v => v = b
    | none => el0ReadByte? s q = some b

/-- A completed access: every byte of `L` was performed. -/
abbrev MemDoneCut (s t : State) (L : List (Bool × BitVec 64 × Nat))
    (Wr : List (BitVec 64 × BitVec 8)) : Prop :=
  MemFaultCut s t L (accBytes L).length Wr

/-- An aborted access: a strict prefix of `L` was performed. -/
def MemAbortCut (s t : State) (L : List (Bool × BitVec 64 × Nat)) (n : Nat)
    (Wr : List (BitVec 64 × BitVec 8)) :
    Prop :=
  MemFaultCut s t L n Wr ∧ n < (accBytes L).length

end

end IsaWitness.Std.Leak
