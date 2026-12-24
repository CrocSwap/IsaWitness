/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Copy

/-!
# `ModelIface.Arch.Export.FetchByBytes`: the instruction fetch computed from known bytes

`fetch_of_known`: the model's `__FetchInstr` equals `fetch (front ks ..) ∅`, a copy of it that gets
its bytes from a function: first from the list `ks`, for every other address from the memory `m`.
The theorem does not say that `ks` holds all bytes the fetch reads. That shows only in use: if `m`
is a constant that cannot be unfolded, the right side computes to a result only when every byte it
needs is in `ks`.

The equation is about the whole result, also when that is an error (for instance a fault).

The last condition is that the copy ends with the memory it started with. It is needed: a page walk
can write access flags, so "a fetch leaves the memory unchanged" is false in general. The copy marks
the memory (sets it to `∅`) where the model could write, and a marked fetch does not meet the
condition; the theorem says nothing about it. Marked are: a hardware update of a translation table
entry, every stage 2 translation, and the AArch32 reads. So the theorem is of use where stage 2 is
off and the access flags needed are already set.

For a concrete start state all conditions can be checked by computation. Use constants for the
registers, and for the memory a constant that the kernel cannot unfold.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.FetchByBytes
set_option autoImplicit false

/-- The model's fetch with its bytes from `bytes`; where the model could write memory, it stops with
the memory set to `p`. -/
def fetch (bytes : Nat → Option (BitVec 8)) (p : Std.ExtHashMap Nat (BitVec 8)) (pc : BitVec 64) :
    SailM (__InstrEnc × BitVec 32) :=
  Copy.__FetchInstr bytes p pc

/-- Look into the list first, then ask `g`. -/
def front : List (Nat × BitVec 8) → (Nat → Option (BitVec 8)) → Nat → Option (BitVec 8)
  | [], g, a => g a
  | e :: es, g, a => cond (Nat.beq e.1 a) (some e.2) (front es g a)

/-- Entries that agree with `g` change nothing. -/
theorem front_eq (ks : List (Nat × BitVec 8)) (g : Nat → Option (BitVec 8))
    (h : ∀ e ∈ ks, g e.1 = some e.2) (a : Nat) : front ks g a = g a := by
  induction ks with
  | nil => rfl
  | cons e es ih =>
    rw [front, ih fun q m => h q (List.mem_cons_of_mem _ m)]
    cases k : Nat.beq e.1 a with
    | false => rfl
    | true =>
      have := Nat.eq_of_beq_eq_true k
      subst this
      exact (h e List.mem_cons_self).symm

/-- **The fetch with its bytes from a function that agrees with the memory.** If the copy ends with the memory it
started with, the model's fetch gives the same result. -/
theorem fetch_of_bytes {m p : Std.ExtHashMap Nat (BitVec 8)} (ne : m ≠ p)
    {bytes : Nat → Option (BitVec 8)} (h : ∀ a, bytes a = m.get? a) (pc : BitVec 64)
    (s : IsaWitness.Std.Kit.Closure.St) (hs : s.mem = m) (e : memOf (fetch bytes p pc s) = m) :
    __FetchInstr pc s = fetch bytes p pc s :=
  (Same.__FetchInstr h pc).same ne s hs e

/-- The same with the bytes in a list. -/
theorem fetch_of_known {m : Std.ExtHashMap Nat (BitVec 8)} {ks : List (Nat × BitVec 8)}
    (nonempty : ks ≠ []) (known : ∀ e ∈ ks, m.get? e.1 = some e.2) (pc : BitVec 64)
    (s : IsaWitness.Std.Kit.Closure.St) (hs : s.mem = m)
    (e : memOf (fetch (front ks fun a => m.get? a) ∅ pc s) = m) :
    __FetchInstr pc s = fetch (front ks fun a => m.get? a) ∅ pc s := by
  refine fetch_of_bytes ?_ (front_eq ks _ known) pc s hs e
  intro empty
  obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have q := known k List.mem_cons_self
  rw [empty] at q
  simp at q

end IsaWitness.Std.FetchByBytes
end
