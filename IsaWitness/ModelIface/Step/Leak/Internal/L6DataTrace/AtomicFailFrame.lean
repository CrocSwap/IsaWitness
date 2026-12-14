/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.TypedSingleNoSve
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

def atomicCmpFail {k : Nat} (op : MemAtomicOp) (cmp old : BitVec k) : Bool :=
  match op with
  | .MemAtomicOp_CAS | .MemAtomicOp_GCSSS1 => cmp != old
  | _ => false

theorem atomicCmpFail_eq_result {k : Nat} (op : MemAtomicOp) (old cmp operand : BitVec k) :
    atomicCmpFail op cmp old = (Mem.Store.Atomic.result op old cmp operand).1 := by
  cases op <;> rfl

theorem atomicCmpFail_cas_ne {k : Nat} {op : MemAtomicOp} {cmp old : BitVec k}
    (hcas : op = .MemAtomicOp_CAS) (hne : cmp ≠ old) :
    atomicCmpFail op cmp old = true := by
  subst hcas
  simp [atomicCmpFail, hne]

theorem atomicCmpFail_cas_eq {k : Nat} {op : MemAtomicOp} {cmp : BitVec k}
    (hcas : op = .MemAtomicOp_CAS) :
    atomicCmpFail op cmp cmp = false := by
  subst hcas
  simp [atomicCmpFail]

theorem writeVAs_read_accBytes (va : BitVec 64) (n : Nat) :
    writeVAs (accBytes [(false, va, n)]) = [] := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, writeVAs]
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem atomicFail_cutV3_of_trace {s t : State} {va : BitVec 64} {n : Nat}
    (pref : EventsPrefix s t)
    (h3 : dataVATraceV3 (eventDelta s t) = [(some va.toNat, n, false)])
    (h2 : dataVATraceV2 (eventDelta s t) = [(some va.toNat, n, false)])
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  obtain ⟨hns, hEq, hB3⟩ := single_noSve h3 h2
  refine ⟨⟨⟨pref, Nat.le_refl _, ?_, ?_, ?_⟩, ?_⟩, hns⟩
  · intro b
    rw [List.take_length, ← hEq]
    exact hB3 b
  · rw [List.take_length, writeVAs_read_accBytes]; rfl
  · intro q hq b hb; exact hframe q hq b hb
  · intro b; rw [List.take_length]; exact hB3 b

end TypedMem
end IsaWitness.Std.Leak
