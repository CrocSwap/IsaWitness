/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.MemReify
public import IsaWitness.Std.MemModel.Exec
@[expose] public section
/-!
# B3: the candidate execution of a Sail run (AX-bridge thread semantics)

A run's logged memory accesses that an access classifier (`AccCls`) maps to explicit accesses
become byte events (`BAcc`): one per byte, so a read whose bytes come from several writes reads
each byte from one write (`rf` is functional). `sm` is the identity on byte events: each byte is
its own single-copy-atomic unit. (Grouping the bytes of an access in `sm` is incompatible with
`SinglePEExec`, whose `po_total_m` and `sm_comp_ord` force `sm` to be trivial on memory events;
agreed with launch-1. The access is kept in `BAcc.acc`.) `toExec bs m0` is the candidate
execution: `po` is log order, `co` is the initial write then log order per byte, and a read byte
reads from the latest earlier write to its byte, else from the initial write, whose value is `m0`
(`evVal_read`: the read value is the replay of the earlier byte writes). `rmw = lxsx ∪ amo`:
`lxsx` pairs an exclusive read byte with the next exclusive write byte to it, `amo` the read and
write bytes of one atomic instruction.

`armCls` is the classifier of the Arm model: `AK_explicit` accesses, and the `AK_arch` accesses
with a memory effect of the instruction (ASIMD, SVE, SME, DC ZVA, GCS). Excluded: instruction
fetches (`AK_ifetch`, which only start a new instruction instance), translation-table walks
(`AK_ttw`) and the `AK_arch` kinds IC, DC maintenance, AT, NV2, SPE and GPTW; a `memWrite` with
no value (tag-only) has no memory effect (as in `MemReify.applyEvent`) and is no event.

Scope (reviewer-2 MED-B3b): barriers, register events and dependencies (`iico*`) are not events,
so `toExec` serves the single-thread internal axioms (O-B3a/b/c, `SinglePE`) only, not the
multi-thread ordering axioms. Open items for the multi-thread step: single-copy atomicity of a
multi-byte access (`sm`), and the acquire-PC/release strength of FEAT_LRCPC3 `LDAP1`/`STL1`, which
the model logs as `AK_arch (SAcc_ASIMD _)` without strength, so `armCls` gives it a plain normal
kind (reviewer-2 MED-B3f). Chip-agnostic (D1629): the variant `v` is only a parameter, and
the classifier is a parameter of the generic part.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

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

/-! ## From a Sail event log to byte accesses -/

/-- The byte accesses of one explicit access of kind `k` to the (address, byte) list `l`. -/
def bytesOfAccess (w : Bool) (l : List (Nat × BitVec 8)) (k : Explicit_access_kind)
    (acc inst : Nat) : List BAcc :=
  l.map fun p =>
    { isWrite := w, addr := BitVec.ofNat 64 p.1, val := p.2, acc, inst,
      acq := !w && k.strength == .AS_rel_or_acq, acqPC := !w && k.strength == .AS_acq_rcpc,
      rel := w && k.strength != .AS_normal, excl := k.variety == .AV_exclusive,
      atomic := k.variety == .AV_atomic_rmw }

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

/-! ## The candidate execution of byte accesses -/

variable (bs : List BAcc)

/-- Events: the byte accesses, and one initial write per address. -/
abbrev BEv := Fin bs.length ⊕ Addr

variable {bs}

/-- The address of an event. -/
def locOf : BEv bs → Addr
  | .inl i => bs[i].addr
  | .inr a => a

/-- Whether an event writes (initial writes do). -/
def isWr : BEv bs → Bool
  | .inl i => bs[i].isWrite
  | .inr _ => true

variable (bs)

/-- The latest write before position `i` to address `a`. -/
def lastW (a : Addr) : Nat → Option (Fin bs.length)
  | 0 => none
  | i + 1 => if h : i < bs.length then
      (if bs[i].isWrite ∧ bs[i].addr = a then some ⟨i, h⟩ else lastW a i) else lastW a i

/-- The write a read byte reads from: the latest earlier write to its byte, else the initial
write of its byte. -/
def src (i : Fin bs.length) : BEv bs :=
  match lastW bs bs[i].addr i.val with
  | some j => .inl j
  | none => .inr bs[i].addr

variable {bs}

/-- The value of a write event (initial writes hold `m0`). -/
def wVal (m0 : Addr → BitVec 8) : BEv bs → BitVec 8
  | .inl i => bs[i].val
  | .inr a => m0 a

/-- The value of an event: written, or read from its source. -/
def evVal (m0 : Addr → BitVec 8) : BEv bs → BitVec 8
  | .inl i => if bs[i].isWrite then bs[i].val else wVal m0 (src bs i)
  | .inr a => m0 a

/-- The `Exec` event of a byte event. -/
def evOf (m0 : Addr → BitVec 8) (e : BEv bs) : IsaWitness.Std.MemModel.Event :=
  match e with
  | .inl i =>
    { kind := if bs[i].isWrite then .write else .read, isAcquire := bs[i].acq,
      isAcquirePC := bs[i].acqPC, isRelease := bs[i].rel, isExclusive := bs[i].excl,
      isAtomic := bs[i].atomic, tid := some 0, loc := some bs[i].addr, size := 1,
      val := (evVal m0 e).zeroExtend 64, instId := bs[i].inst }
  | .inr a =>
    { kind := .write, isInit := true, tid := none, loc := some a, size := 1,
      val := (m0 a).zeroExtend 64 }

/-- Coherence: per byte, the initial write first, then the writes in log order. -/
def coB : Rel (BEv bs) := fun a b =>
  isWr a = true ∧ isWr b = true ∧ locOf a = locOf b ∧
  match a, b with
  | .inr _, .inl _ => True
  | .inl i, .inl j => i < j
  | _, _ => False

/-- An atomic read-modify-write of one byte: read then write of the same byte in one
instruction, both atomic. -/
def rmwB : Rel (BEv bs) := fun a b =>
  ∃ i j : Fin bs.length, a = .inl i ∧ b = .inl j ∧ i < j ∧ bs[i].isWrite = false ∧
    bs[j].isWrite = true ∧ bs[i].atomic = true ∧ bs[j].atomic = true ∧
    bs[i].inst = bs[j].inst ∧ bs[i].addr = bs[j].addr

/-- A load-exclusive/store-exclusive pair of one byte: an exclusive read byte and a later
exclusive write byte to it, with no other exclusive access between them. -/
def lxsxB : Rel (BEv bs) := fun a b =>
  ∃ i j : Fin bs.length, a = .inl i ∧ b = .inl j ∧ i < j ∧ bs[i].isWrite = false ∧
    bs[j].isWrite = true ∧ bs[i].excl = true ∧ bs[j].excl = true ∧ bs[i].addr = bs[j].addr ∧
    ∀ k : Fin bs.length, i < k → k < j → bs[k].excl = true →
      bs[k].acc = bs[i].acc ∨ bs[k].acc = bs[j].acc

variable (bs)

/-- The candidate execution of byte accesses `bs` from initial memory `m0`. -/
def toExec (m0 : Addr → BitVec 8) : CandidateExec (BEv bs) where
  ev := evOf m0
  po := fun a b => ∃ i j : Fin bs.length, a = .inl i ∧ b = .inl j ∧ i < j
  rf := fun w r => ∃ i : Fin bs.length, r = .inl i ∧ bs[i].isWrite = false ∧ w = src bs i
  co := coB
  rmw := rUnion lxsxB rmwB
  amo := rmwB
  lxsx := lxsxB
  sm := fun a b => ∃ i : Fin bs.length, a = .inl i ∧ b = .inl i
  iicoData := rEmpty
  iicoCtrl := rEmpty
  iicoOrder := rEmpty

/-! ## Basic facts -/

theorem lastW_spec {a : Addr} {i : Nat} {j : Fin bs.length} (h : lastW bs a i = some j) :
    j.val < i ∧ bs[j].isWrite = true ∧ bs[j].addr = a := by
  induction i with
  | zero => simp [lastW] at h
  | succ i ih =>
    simp only [lastW] at h
    split at h
    · split at h
      · rename_i hw; cases h; exact ⟨Nat.lt_succ_self _, hw.1, hw.2⟩
      · exact (fun ⟨x, y, z⟩ => ⟨Nat.lt_succ_of_lt x, y, z⟩) (ih h)
    · exact (fun ⟨x, y, z⟩ => ⟨Nat.lt_succ_of_lt x, y, z⟩) (ih h)

variable {bs}

theorem src_isWr (i : Fin bs.length) :
    isWr (src bs i) = true ∧ locOf (src bs i) = bs[i].addr := by
  unfold src
  split
  · rename_i j hj; exact (fun ⟨_, y, z⟩ => ⟨y, z⟩) (lastW_spec bs hj)
  · exact ⟨rfl, rfl⟩

theorem W_iff (m0 : Addr → BitVec 8) (e : BEv bs) : (toExec bs m0).W e ↔ isWr e = true := by
  cases e <;>
    simp [toExec, evOf, isWr, CandidateExec.W, CandidateExec.setOf, Event.isW] <;>
    split <;> simp_all

theorem R_iff (m0 : Addr → BitVec 8) (e : BEv bs) : (toExec bs m0).R e ↔ isWr e = false := by
  cases e <;>
    simp [toExec, evOf, isWr, CandidateExec.R, CandidateExec.setOf, Event.isR] <;>
    split <;> simp_all

theorem locRel_iff (v : Variant) (m0 : Addr → BitVec 8) (a b : BEv bs) :
    (toExec bs m0).locRel v a b ↔ locOf a = locOf b := by
  have hn : ∀ x y : Addr, (x.toNat < y.toNat + 1 && y.toNat < x.toNat + 1) = true ↔ x = y := by
    intro x y; simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro h; subst h; omega
  unfold CandidateExec.locRel
  cases a <;> cases b <;> split <;>
    simp [toExec, evOf, locOf, Event.overlapsLoc, Event.sameExactLoc, hn]

/-! ## O-B3a: well-formedness -/

theorem toExec_wellFormed (v : Variant) (m0 : Addr → BitVec 8) :
    (toExec bs m0).WellFormed v where
  rf_type := by
    rintro w r ⟨i, rfl, hr, rfl⟩
    refine ⟨(W_iff m0 _).2 (src_isWr i).1, (R_iff m0 _).2 hr, (locRel_iff v m0 _ _).2 ?_⟩
    exact (src_isWr i).2
  rf_func := by
    rintro w₁ w₂ r ⟨i, rfl, _, rfl⟩ ⟨i', h, _, rfl⟩
    cases h; rfl
  co_loc := by
    rintro a b ⟨ha, hb, hl, _⟩
    exact ⟨(W_iff m0 _).2 ha, (W_iff m0 _).2 hb, (locRel_iff v m0 _ _).2 hl⟩
  co_irrefl := by
    rintro (i | a) ⟨_, _, _, h⟩
    · exact Nat.lt_irrefl _ h
    · exact h
  co_trans := by
    rintro (i | a) (j | b) (k | c) ⟨h1, _, l1, o1⟩ ⟨_, h3, l2, o2⟩ <;>
      first | exact absurd o1 id | exact absurd o2 id | skip
    · exact ⟨h1, h3, l1.trans l2, Nat.lt_trans o1 o2⟩
    · exact ⟨h1, h3, l1.trans l2, trivial⟩
  co_total_same_loc := by
    rintro (i | a) (j | b) h1 h2 hl hne <;>
      have h1 := (W_iff m0 _).1 h1 <;> have h2 := (W_iff m0 _).1 h2 <;>
      have hl := (locRel_iff v m0 _ _).1 hl
    · rcases Nat.lt_or_gt_of_ne (fun h => hne (congrArg Sum.inl (Fin.ext h))) with h | h
      · exact Or.inl ⟨h1, h2, hl, h⟩
      · exact Or.inr ⟨h2, h1, hl.symm, h⟩
    · exact Or.inr ⟨h2, h1, hl.symm, trivial⟩
    · exact Or.inl ⟨h1, h2, hl, trivial⟩
    · exact absurd (congrArg Sum.inr hl) hne
  rmw_type := by
    rintro r w (⟨i, j, rfl, rfl, hij, hr, hw, _, _, ha, _⟩ |
      ⟨i, j, rfl, rfl, hij, hr, hw, _, _, _, ha⟩)
    · exact ⟨(R_iff m0 _).2 hr, (W_iff m0 _).2 hw, ⟨i, j, rfl, rfl, hij⟩,
        (locRel_iff v m0 _ _).2 ha⟩
    · exact ⟨(R_iff m0 _).2 hr, (W_iff m0 _).2 hw, ⟨i, j, rfl, rfl, hij⟩,
        (locRel_iff v m0 _ _).2 ha⟩

/-! ## Read values: the replay of the earlier byte writes -/

/-- Memory after replaying the byte writes of `l` on `m0`. -/
def bReplay (m0 : Addr → BitVec 8) (l : List BAcc) : Addr → BitVec 8 :=
  l.foldl (fun m b => if b.isWrite then fun x => if x = b.addr then b.val else m x else m) m0

theorem bReplay_take (m0 : Addr → BitVec 8) (a : Addr) :
    ∀ n, n ≤ bs.length → bReplay m0 (bs.take n) a =
      match lastW bs a n with
      | some j => bs[j].val
      | none => m0 a
  | 0, _ => by simp [bReplay, lastW]
  | n + 1, h => by
    have ih := bReplay_take m0 a n (Nat.le_of_succ_le h)
    have hn : n < bs.length := h
    rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]
    simp only [bReplay, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    simp only [lastW, hn, ↓reduceDIte]
    by_cases hw : bs[n].isWrite = true <;> by_cases ha : bs[n].addr = a
    · simp [hw, ha]
    · have ha' : ¬ a = bs[n].addr := fun e => ha e.symm
      simp [hw, ha, ha', ih]
    · simp [hw, ih]
    · simp [hw, ih]

/-- A read byte reads the replay, on `m0`, of the byte writes before it. -/
theorem evVal_read (m0 : Addr → BitVec 8) (i : Fin bs.length) (hr : bs[i].isWrite = false) :
    evVal m0 (.inl i) = bReplay m0 (bs.take i) bs[i].addr := by
  rw [bReplay_take m0 _ i (Nat.le_of_lt i.isLt)]
  simp only [evVal, hr, src, Bool.false_eq_true, ite_false]
  cases lastW bs bs[i].addr i <;> rfl

end IsaWitness.Std.MemModel.Bridge.Thread
