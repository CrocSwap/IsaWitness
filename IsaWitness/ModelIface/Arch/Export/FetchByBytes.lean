/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Copy

/-!
# `ModelIface.Arch.Export.FetchByBytes`: the instruction fetch computed from known bytes

`fetch_of_known`: to know what the model's `__FetchInstr` does in a state, it is enough to know
the bytes it reads. Put them in a list `ks`; `fetch (front ks ..) ∅` is a copy of the model's fetch
that looks into the list first. If it ends with the memory it started with, the model's fetch gives
the same result.

The last condition is needed: a page walk can write access flags, so "a fetch leaves the memory
unchanged" is false in general. The copy marks the memory (sets it to `∅`) where the model could
write. A marked fetch does not meet the last condition, so the theorem says nothing about it. Marked
are: a hardware update of a translation table entry, every stage 2 translation (so a system with
stage 2 on is outside), and the AArch32 reads.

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

/-- **The fetch depends on the memory only through its bytes.** If the copy ends with the memory it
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
