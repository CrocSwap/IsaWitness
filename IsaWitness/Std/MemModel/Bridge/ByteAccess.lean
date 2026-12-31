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
  discarded : Bool := false
  /-- A read exempt from hazard order by SVE, SME or a vector load in streaming mode.
      HBBTV keeps order with FEAT_SME_FA64 for streaming ASIMD. We drop it there too. -/
  dropsReadHazard : Bool := false
  /-- SVE or SME read, excluding streaming Advanced SIMD.
      Treating SME loads as SVE loads is our choice and only weakens order. -/
  isScalableRead : Bool := false
  /-- Final write exempt from explicit hazard order under the B2.3.7 note. -/
  dropsWriteHazard : Bool := false
  ntRead : Bool := false
  deriving DecidableEq, Repr

/-- A load barrier omits reads of atomics whose result is discarded (DDI 0487 B2.3,
C3.2.17). Pair instructions use the conservative rule that either result can be 31.
The variety survives on writes, but only read bytes carry the event mark. -/
def BAcc.noRet (b : BAcc) : Bool := b.discarded && !b.isWrite

/-! ## From a Sail event log to byte accesses -/

/-- The byte accesses of one explicit access of kind `k` to the (address, byte) list `l`. -/
def bytesOfAccess (w : Bool) (l : List (Nat × BitVec 8)) (k : Explicit_access_kind)
    (acc inst : Nat) (sve : Bool := false) (scalable : Bool := false) (nt : Bool := false) : List BAcc :=
  l.map fun p =>
    { isWrite := w, addr := BitVec.ofNat 64 p.1, val := p.2, acc, inst,
      acq := !w && k.strength == .AS_rel_or_acq, acqPC := !w && k.strength == .AS_acq_rcpc,
      rel := w && k.strength != .AS_normal, excl := k.variety == .AV_exclusive,
      atomic := k.variety == .AV_atomic_rmw || k.variety == .AV_atomic_rmw_noret,
      discarded := k.variety == .AV_atomic_rmw_noret, dropsReadHazard := !w && sve,
      isScalableRead := !w && scalable, ntRead := !w && nt,
      dropsWriteHazard := w && scalable }

/-- Every read byte of the discarded-result variety is marked at every strength. -/
theorem noRet_of_atomic_read {l : List (Nat × BitVec 8)} {k : Explicit_access_kind}
    {acc inst : Nat} {b : BAcc} (hb : b ∈ bytesOfAccess false l k acc inst)
    (ha : k.variety = .AV_atomic_rmw_noret) : b.noRet = true := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  change ((k.variety == .AV_atomic_rmw_noret) && !false) = true
  rw [ha]
  rfl

/-- Only atomics are marked: a plain or exclusive access (`LDR`, `LDAR`, `LDXR`) never is. -/
theorem noRet_eq_false_of_not_atomic {w : Bool} {l : List (Nat × BitVec 8)}
    {k : Explicit_access_kind} {acc inst : Nat} {b : BAcc}
    (hb : b ∈ bytesOfAccess w l k acc inst) (ha : k.variety ≠ .AV_atomic_rmw_noret) :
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
  | .AK_arch (.SAcc_NT_GPR _) | .AK_arch (.SAcc_NT_ASIMD _)
  | .AK_arch (.SAcc_NT_SVE _) | .AK_arch (.SAcc_NT_SME _)
  | .AK_arch (.SAcc_DCZero _) | .AK_arch (.SAcc_GCS _) => some ⟨.AV_plain, .AS_normal⟩
  | _ => none

/-- Keep this information from the raw kind before classification erases it. -/
def ntKind : Access_kind ArmFull.arm_acc_type → Bool
  | .AK_arch (.SAcc_NT_GPR _) | .AK_arch (.SAcc_NT_ASIMD _)
  | .AK_arch (.SAcc_NT_SVE _) | .AK_arch (.SAcc_NT_SME _) => true
  | _ => false

/-- SVE, SME and streaming ASIMD reads get the exception, even with FEAT_SME_FA64. -/
def sveKind : Access_kind ArmFull.arm_acc_type → Bool
  | .AK_arch (.SAcc_SVE _) | .AK_arch (.SAcc_SME _)
  | .AK_arch (.SAcc_NT_SVE _) | .AK_arch (.SAcc_NT_SME _) => true
  | .AK_arch (.SAcc_ASIMD streaming) | .AK_arch (.SAcc_NT_ASIMD streaming) => streaming
  | _ => false

/-- SVE and SME kinds supply the scalable read and final write marks. -/
def scalableKind : Access_kind ArmFull.arm_acc_type → Bool
  | .AK_arch (.SAcc_SVE _) | .AK_arch (.SAcc_SME _)
  | .AK_arch (.SAcc_NT_SVE _) | .AK_arch (.SAcc_NT_SME _) => true
  | _ => false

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
      bytesOfAccess false (readList m pa size) k acc inst (sveKind kd) (scalableKind kd) (ntKind kd) ++
        bytesOfLog es m (acc + 1) inst
    | none => bytesOfLog es m acc inst
  | e@(.memWrite pa size _ kd (some v) _) :: es, m, acc, inst =>
    match cls kd with
    | some k =>
      bytesOfAccess true (writeList pa size v) k acc inst false (scalableKind kd) ++
        bytesOfLog es (applyEvent m e) (acc + 1) inst
    | none => bytesOfLog es (applyEvent m e) acc inst
  | e :: es, m, acc, inst => bytesOfLog es (applyEvent m e) acc inst

end IsaWitness.Std.MemModel.Bridge.Thread
