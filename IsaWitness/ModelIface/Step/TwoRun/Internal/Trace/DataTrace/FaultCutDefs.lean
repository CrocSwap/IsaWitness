/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def writeVAs (bs : List VByte) : List (Option Nat) :=
  bs.filterMap fun b => if b.1 then some b.2 else none

export IsaWitness.Std.ByteLog (lastWrite)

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

abbrev MemDoneCut (s t : State) (L : List (Bool × BitVec 64 × Nat)) (Wr : List (BitVec 64 × BitVec
  8)) : Prop :=
  MemFaultCut s t L (accBytes L).length Wr

def MemAbortCut (s t : State) (L : List (Bool × BitVec 64 × Nat)) (n : Nat) (Wr : List (BitVec 64 ×
  BitVec 8)) :
    Prop :=
  MemFaultCut s t L n Wr ∧ n < (accBytes L).length

end IsaWitness.Std.Leak
