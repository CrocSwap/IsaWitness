/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WriteReplay
public import IsaWitness.Std.MemModel.Exec

@[expose] public section
namespace IsaWitness.Std.MemModel.Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel
set_option autoImplicit false

/-- One byte of a logged explicit memory access. Its value is the byte written, or for a read
the byte Sail's read returns: the replay of the earlier logged writes (`bytesOfLog`). -/
structure BAcc where
  isWrite : Bool
  addr : Addr
  /-- The byte written, or the byte Sail's read returns. -/
  val : BitVec 8 := 0
  /-- Index of the access the byte belongs to. -/
  acc : Nat
  /-- Instruction instance. -/
  inst : Nat
  acq : Bool := false
  acqPC : Bool := false
  rel : Bool := false
  excl : Bool := false
  atomic : Bool := false
  deriving DecidableEq, Repr

/-- The byte is marked "the atomic returns no value" (`NoRet`): it is the read of an atomic
read-modify-write that is not acquire.

Arm's rule is narrower: a load barrier (`DMB LD`, `DSB LD`) does not order the read of an atomic
instruction whose destination register is WZR or XZR (DDI 0487, B2.3, DSB-ordered-before and
Barrier-ordered-before; C3.2.17). The log does not carry the destination register, so this marks
every such atomic and also those that do return a value (`LDADDL X5, X2, [X3]`). For the latter we
promise LESS order than Arm: `DMB ISHLD` after them loses its edge from that read. That is sound, and it is a loss.
An acquire read needs no mark: it is ordered before everything after it anyway, and Arm gives no
acquire semantics for a single result register of 31 (WZR or XZR). CASP keeps its acquire
even when the second result register is 31.
Load-exclusives (`LDXR`) are not atomic read-modify-writes here and are never marked. -/
def BAcc.noRet (b : BAcc) : Bool := b.atomic && !b.isWrite && !b.acq

/-! ## From a Sail event log to byte accesses -/

/-- The byte accesses of one explicit access of kind `k` to the (address, byte) list `l`. -/
def bytesOfAccess (w : Bool) (l : List (Nat × BitVec 8)) (k : Explicit_access_kind)
    (acc inst : Nat) : List BAcc :=
  l.map fun p =>
    { isWrite := w, addr := BitVec.ofNat 64 p.1, val := p.2, acc, inst,
      acq := !w && k.strength == .AS_rel_or_acq, acqPC := !w && k.strength == .AS_acq_rcpc,
      rel := w && k.strength != .AS_normal, excl := k.variety == .AV_exclusive,
      atomic := k.variety == .AV_atomic_rmw }

/-- No atomic read escapes: each of its bytes is acquire or marked `noRet`. So the read of an
atomic with destination WZR or XZR is marked, provided the decoder gave it no acquire. -/
theorem noRet_of_atomic_read {l : List (Nat × BitVec 8)} {k : Explicit_access_kind}
    {acc inst : Nat} {b : BAcc} (hb : b ∈ bytesOfAccess false l k acc inst)
    (ha : k.variety = .AV_atomic_rmw) : b.acq = true ∨ b.noRet = true := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  obtain ⟨va, st⟩ := k
  cases va <;> cases st <;>
    first
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact absurd ha (by decide)

/-- Only atomics are marked: a plain or exclusive access (`LDR`, `LDAR`, `LDXR`) never is. -/
theorem noRet_eq_false_of_not_atomic {w : Bool} {l : List (Nat × BitVec 8)}
    {k : Explicit_access_kind} {acc inst : Nat} {b : BAcc}
    (hb : b ∈ bytesOfAccess w l k acc inst) (ha : k.variety ≠ .AV_atomic_rmw) :
    b.noRet = false := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  obtain ⟨va, st⟩ := k
  cases va <;>
    first
      | rfl
      | exact (ha rfl).elim

/-- An access classifier: `some k` for an access that is an explicit access of kind `k`,
`none` for one that is not an event. -/
abbrev AccCls := Access_kind ArmFull.arm_acc_type → Option Explicit_access_kind

/-- The classifier of the Arm model (see the module doc). -/
def armCls : AccCls
  | .AK_explicit k => some k
  | .AK_arch (.SAcc_ASIMD _) | .AK_arch (.SAcc_SVE _) | .AK_arch (.SAcc_SME _)
  | .AK_arch (.SAcc_DCZero _) | .AK_arch (.SAcc_GCS _) => some ⟨.AV_plain, .AS_normal⟩
  | _ => none

variable (cls : AccCls)

/-- The (address, byte) list of a read of `size` bytes at `pa` from memory `m`. -/
def readList (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat) : List (Nat × BitVec 8) :=
  (List.range size).map fun i => (pa + i, m.getD (pa + i) 0)

/-- Byte accesses of a log run from memory `m`, with the next access index and the current
instruction instance. A read byte carries the byte of the memory at that point of the log, which
is `m` with the earlier logged writes replayed (`applyEvent`, as in `MemReify`). -/
def bytesOfLog : List Sail.ConcurrencyInterfaceV1.Event → Std.ExtHashMap Nat (BitVec 8) →
    Nat → Nat → List BAcc
  | [], _, _, _ => []
  | .memRead _ _ _ (.AK_ifetch _) _ :: es, m, acc, inst => bytesOfLog es m acc (inst + 1)
  | .memRead pa size _ kd _ :: es, m, acc, inst =>
    match cls kd with
    | some k =>
      bytesOfAccess false (readList m pa size) k acc inst ++ bytesOfLog es m (acc + 1) inst
    | none => bytesOfLog es m acc inst
  | e@(.memWrite pa size _ kd (some v) _) :: es, m, acc, inst =>
    match cls kd with
    | some k =>
      bytesOfAccess true (writeList pa size v) k acc inst ++
        bytesOfLog es (applyEvent m e) (acc + 1) inst
    | none => bytesOfLog es (applyEvent m e) acc inst
  | e :: es, m, acc, inst => bytesOfLog es (applyEvent m e) acc inst

end IsaWitness.Std.MemModel.Bridge.Thread
