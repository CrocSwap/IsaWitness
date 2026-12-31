/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Exec
@[expose] public section
/-!
# B3: read values of the candidate execution are Sail's read values

For a log `log` run from memory `m` (`bytesOfLog cls log m`), the candidate execution
`toExec bs (memFn m)` has:
* initial writes holding the pre-run memory `m` (`memFn m`, by construction);
* `po` = log order (by construction);
* every event's value equal to the byte Sail wrote or read (`toExec_val`): a read byte reads from
  the latest earlier write to its byte, or the initial write, and that is the byte of `m` with the
  earlier logged writes replayed, which is the memory Sail's `readBytes` reads (`MemReify`).

The premises are on the log: every logged write with a value is an event (`Covered`, i.e. no
unclassified write such as a hardware translation-table update changes memory), and every access
lies below `2 ^ 64` (`InRange`), so byte addresses do not wrap.

`exec_val_ttw` also permits unclassified translation-table writes that
touch no classified byte in the log. Both statements use the same replay
induction, with agreement required only at classified bytes.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

/-- The byte function of a Sail memory (absent bytes read as `0`; Sail's read fails on them). -/
def memFn (m : Std.ExtHashMap Nat (BitVec 8)) : Addr → BitVec 8 := fun a => m.getD a.toNat 0

variable (cls : AccCls)

/-- A logged write with a value is an event. -/
def Covered : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ kd (some _) _ => (cls kd).isSome
  | _ => True

/-- A logged access lies below `2 ^ 64`. -/
def InRange : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memRead pa size _ _ _ => pa + size ≤ 2 ^ 64
  | .memWrite pa size _ _ _ _ => pa + size ≤ 2 ^ 64
  | _ => True

/-- Each read byte holds the replay, on `f`, of the byte writes before it. -/
def GoodFrom (f : Addr → BitVec 8) (l : List BAcc) : Prop :=
  ∀ j (h : j < l.length), l[j].isWrite = false → bReplay f (l.take j) l[j].addr = l[j].val

theorem bReplay_append (f : Addr → BitVec 8) (a b : List BAcc) :
    bReplay f (a ++ b) = bReplay (bReplay f a) b := by
  simp [bReplay, List.foldl_append]

theorem GoodFrom.append {f : Addr → BitVec 8} {a b : List BAcc} (ha : GoodFrom f a)
    (hb : GoodFrom (bReplay f a) b) : GoodFrom f (a ++ b) := by
  intro j h hr
  by_cases hj : j < a.length
  · rw [List.getElem_append_left hj] at hr ⊢
    rw [List.take_append_of_le_length (Nat.le_of_lt hj)]
    exact ha j hj hr
  · have hj' : j - a.length < b.length := by simp at h; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hj)] at hr ⊢
    have ht : (a ++ b).take j = a ++ b.take (j - a.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [ht, bReplay_append]
    exact hb _ hj' hr

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bReplay_reads_both (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) (flag scalable nt : Bool) :
    bReplay f (bytesOfAccess false l k acc inst flag scalable nt) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    simp only [bytesOfAccess, List.map_cons, bReplay, List.foldl_cons] at ih ⊢; exact ih f

theorem bReplay_reads_marked (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) (flag : Bool) :
    bReplay f (bytesOfAccess false l k acc inst flag) = f :=
  bReplay_reads_both f l k acc inst flag false false

theorem bReplay_reads (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) :
    bReplay f (bytesOfAccess false l k acc inst) = f :=
  bReplay_reads_marked f l k acc inst false

theorem bReplay_writes_scalable (m : Std.ExtHashMap Nat (BitVec 8)) (l : List (Nat × BitVec 8))
    (hl : ∀ p ∈ l, p.1 < 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) (sc : Bool) :
    bReplay (memFn m) (bytesOfAccess true l k acc inst false sc) =
      memFn (l.foldl (fun m p => m.insert p.1 p.2) m) := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    have h1 : memFn (m.insert p.1 p.2) =
        fun x => if x = BitVec.ofNat 64 p.1 then p.2 else memFn m x := by
      funext x
      simp only [memFn, Std.ExtHashMap.getD_insert]
      by_cases hx : x = BitVec.ofNat 64 p.1
      · subst hx; simp [toNat_ofNat_lt (hl p (List.mem_cons_self ..))]
      · have : ¬ p.1 = x.toNat := fun e => hx (by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (hl p (List.mem_cons_self ..)), e])
        simp [hx, this]
    have := ih (m.insert p.1 p.2) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [bytesOfAccess, List.map_cons, bReplay, List.foldl_cons, ite_true] at this ⊢
    rw [← this, h1]

theorem bReplay_writes (m : Std.ExtHashMap Nat (BitVec 8)) (l : List (Nat × BitVec 8))
    (hl : ∀ p ∈ l, p.1 < 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) :
    bReplay (memFn m) (bytesOfAccess true l k acc inst) =
      memFn (l.foldl (fun m p => m.insert p.1 p.2) m) :=
  bReplay_writes_scalable m l hl k acc inst false

theorem GoodFrom.writes_scalable (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) (sc : Bool) :
    GoodFrom f (bytesOfAccess true l k acc inst false sc) := by
  intro j h hr; simp [bytesOfAccess] at hr

theorem GoodFrom.writes (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) :
    GoodFrom f (bytesOfAccess true l k acc inst) :=
  GoodFrom.writes_scalable f l k acc inst false

theorem GoodFrom.reads_both (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat)
    (hr : pa + size ≤ 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) (flag scalable nt : Bool) :
    GoodFrom (memFn m) (bytesOfAccess false (readList m pa size) k acc inst flag scalable nt) := by
  intro j h _
  have hj : j < size := by simpa [bytesOfAccess, readList] using h
  have ht : bReplay (memFn m) ((bytesOfAccess false (readList m pa size) k acc inst flag scalable nt).take j) =
      memFn m := by
    rw [bytesOfAccess, ← List.map_take, ← bytesOfAccess, bReplay_reads_both]
  rw [ht]
  simp [bytesOfAccess, readList, memFn, toNat_ofNat_lt (show pa + j < 2 ^ 64 by omega)]

theorem GoodFrom.reads_marked (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat)
    (hr : pa + size ≤ 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) (flag : Bool) :
    GoodFrom (memFn m) (bytesOfAccess false (readList m pa size) k acc inst flag) :=
  GoodFrom.reads_both m pa size hr k acc inst flag false false

theorem GoodFrom.reads (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat)
    (hr : pa + size ≤ 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) :
    GoodFrom (memFn m) (bytesOfAccess false (readList m pa size) k acc inst) :=
  GoodFrom.reads_marked m pa size hr k acc inst false

theorem writeList_lt (pa size : Nat) (v : BitVec (8 * size)) (hr : pa + size ≤ 2 ^ 64) :
    ∀ p ∈ writeList pa size v, p.1 < 2 ^ 64 := by
  intro p hp
  simp only [writeList, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have := i.isLt; simp only; omega

theorem applyEvent_write (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat) (va : Option Nat)
    (kd : Access_kind ArmFull.arm_acc_type) (v : BitVec (8 * size)) (tag : Option Bool) :
    applyEvent m (.memWrite pa size va kd (some v) tag) =
      (writeList pa size v).foldl (fun m p => m.insert p.1 p.2) m := rfl

/-- A classified read or write touches byte `a` of its physical range.
Include classified writes without a value, even though they emit no byte events. -/
def Touches (cls : AccCls) (e : Sail.ConcurrencyInterfaceV1.Event) (a : Nat) : Prop :=
  match e with
  | .memRead pa n _ kd _ | .memWrite pa n _ kd _ _ =>
    (cls kd).isSome ∧ pa ≤ a ∧ a < pa + n
  | _ => False

/-- Allow an unclassified valued translation-table write only when its bytes
are disjoint from every classified access anywhere in this one log.
This concerns byte separation alone. It does not validate a descriptor update. -/
def CoveredTTW (cls : AccCls) (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, Covered cls e ∨
    match e with
    | .memWrite pa n _ (.AK_ttw _) (some _) _ =>
      ∀ a, pa ≤ a → a < pa + n → ∀ x ∈ log, ¬ Touches cls x a
    | _ => False

theorem coveredTTW_of_covered {cls : AccCls} {log : List Sail.ConcurrencyInterfaceV1.Event}
    (hc : ∀ e ∈ log, Covered cls e) : CoveredTTW cls log :=
  fun e he => .inl (hc e he)

/-- The replay only needs to agree with Sail at classified physical bytes. -/
private def Agrees (cls : AccCls) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (f : Addr → BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ e ∈ log, ∀ a, a < 2 ^ 64 → Touches cls e a → f (BitVec.ofNat 64 a) = memFn m (BitVec.ofNat 64 a)

private theorem replay_at {f g : Addr → BitVec 8} (l : List BAcc) (a : Addr)
    (ha : f a = g a) : bReplay f l a = bReplay g l a := by
  induction l generalizing f g with
  | nil => exact ha
  | cons b bs ih =>
    simp only [bReplay, List.foldl_cons]
    apply ih
    split
    · simp [ha]
    · exact ha

private theorem skip_bytes (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    (a : Nat) (outside : ∀ p ∈ l, p.1 ≠ a) :
    (l.foldl (fun m p => m.insert p.1 p.2) m).getD a 0 = m.getD a 0 := by
  induction l generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q hq => outside q (List.mem_cons_of_mem _ hq))]
    simp [Std.ExtHashMap.getD_insert, outside p (List.mem_cons_self ..)]

private theorem read_agree (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat)
    (f : Addr → BitVec 8) (hr : pa + size ≤ 2 ^ 64)
    (h : ∀ a, pa ≤ a → a < pa + size → f (BitVec.ofNat 64 a) = memFn m (BitVec.ofNat 64 a))
    (k : Explicit_access_kind) (acc inst : Nat) (flag scalable nt : Bool) :
    GoodFrom f (bytesOfAccess false (readList m pa size) k acc inst flag scalable nt) := by
  intro j hj rd
  have hv : j < size := by simpa [bytesOfAccess, readList] using hj
  refine Eq.trans (replay_at _ _ ?_) (GoodFrom.reads_both m pa size hr k acc inst flag scalable nt j hj rd)
  simpa only [bytesOfAccess, readList, List.getElem_map, List.getElem_range] using
    h (pa + j) (by omega) (by omega)

/-- Induct on the remaining events, keeping the original log fixed so
that the same separation condition applies on either side of a write. -/
private theorem goodFrom_ttw_aux (cls : AccCls) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (hc : CoveredTTW cls log) (hr : ∀ e ∈ log, InRange e) :
    ∀ (es : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
      (acc inst : Nat) (f : Addr → BitVec 8), es ⊆ log → Agrees cls log f m →
      GoodFrom f (bytesOfLog cls es m acc inst)
  | [], _, _, _, _, _, _ => fun j h => absurd h (by simp [bytesOfLog])
  | e :: es, m, acc, inst, f, sub, eq => by
    have rest : es ⊆ log := fun _ hx => sub (List.mem_cons_of_mem _ hx)
    have he := sub (List.mem_cons_self ..)
    have hre := hr e he
    have same : ∀ acc inst, applyEvent m e = m →
        GoodFrom f (bytesOfLog cls es (applyEvent m e) acc inst) := by
      intro a i h
      rw [h]
      exact goodFrom_ttw_aux cls log hc hr es m a i f rest eq
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u => exact goodFrom_ttw_aux cls log hc hr es m acc (inst + 1) f rest eq
      | _ =>
        simp only [bytesOfLog]
        split
        · rename_i k hk
          have bound : pa + size ≤ 2 ^ 64 := hre
          refine GoodFrom.append (read_agree m pa size f bound ?_ k acc inst _ _ _) ?_
          · intro a lo hi
            exact eq _ he a (by omega) ⟨by rw [hk]; rfl, lo, hi⟩
          · rw [bReplay_reads_both]
            exact goodFrom_ttw_aux cls log hc hr es m _ _ f rest eq
        · exact goodFrom_ttw_aux cls log hc hr es m _ _ f rest eq
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact same acc inst rfl
      | some v =>
        simp only [bytesOfLog]
        split
        · refine GoodFrom.append (GoodFrom.writes_scalable _ _ _ _ _ _) ?_
          apply goodFrom_ttw_aux cls log hc hr es _ _ _ _ rest
          intro x hx a ha touch
          refine Eq.trans (replay_at _ _ (eq x hx a ha touch)) ?_
          rw [bReplay_writes_scalable m _ (writeList_lt pa size v hre), applyEvent_write]
        · rename_i hk
          have skip := (hc _ he).resolve_left (by simp [Covered, hk])
          cases kd with
          | AK_ttw u =>
            apply goodFrom_ttw_aux cls log hc hr es _ _ _ _ rest
            intro x hx a ha touch
            rw [eq x hx a ha touch, applyEvent_write, memFn, memFn, toNat_ofNat_lt ha]
            symm
            apply skip_bytes
            intro p hp hpa
            simp only [writeList, List.mem_ofFn] at hp
            obtain ⟨i, rfl⟩ := hp
            change pa + i.val = a at hpa
            exact skip a (by omega) (by omega) x hx touch
          | _ => exact False.elim skip
    | _ => exact same acc inst rfl

/-- Main lemma: every read byte of `bytesOfLog cls log m` holds the replay of the byte writes
before it, on `memFn m`. -/
theorem goodFrom_bytesOfLog : ∀ (log : List (Sail.ConcurrencyInterfaceV1.Event))
    (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat),
    (∀ e ∈ log, Covered cls e) → (∀ e ∈ log, InRange e) →
    GoodFrom (memFn m) (bytesOfLog cls log m acc inst)
  | log, m, acc, inst, hc, hr =>
    goodFrom_ttw_aux cls log (coveredTTW_of_covered hc) hr log m acc inst (memFn m)
      (fun _ h => h) (fun _ _ _ _ _ => rfl)

/-- Replay faithfulness under byte separation of unclassified walk writes. -/
theorem toExec_val_ttw (log : List (Sail.ConcurrencyInterfaceV1.Event))
    (m : Std.ExtHashMap Nat (BitVec 8)) (hc : CoveredTTW cls log)
    (hr : ∀ e ∈ log, InRange e) (i : Fin (bytesOfLog cls log m 0 0).length) :
    evVal (memFn m) (.inl i) = (bytesOfLog cls log m 0 0)[i].val := by
  by_cases hw : (bytesOfLog cls log m 0 0)[i].isWrite = true
  · simp only [evVal, hw, ite_true]
  · have rd : (bytesOfLog cls log m 0 0)[i].isWrite = false := by simpa using hw
    rw [evVal_read _ i rd]
    exact goodFrom_ttw_aux cls log hc hr log m 0 0 (memFn m)
      (fun _ h => h) (fun _ _ _ _ _ => rfl) i i.isLt rd

/-- **Read-value faithfulness.** In the candidate execution of a covered, in-range log run from
memory `m`, every event's value (for a read: the value of the write it reads from) is the byte
Sail wrote or read. -/
theorem toExec_val (log : List (Sail.ConcurrencyInterfaceV1.Event))
    (m : Std.ExtHashMap Nat (BitVec 8)) (hc : ∀ e ∈ log, Covered cls e)
    (hr : ∀ e ∈ log, InRange e) (i : Fin (bytesOfLog cls log m 0 0).length) :
    evVal (memFn m) (.inl i) = (bytesOfLog cls log m 0 0)[i].val :=
  toExec_val_ttw cls log m (coveredTTW_of_covered hc) hr i

end IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge
open Thread
set_option autoImplicit false

/-- On one in-range Sail log, every byte event selected by `armCls` has
its Sail value. Unclassified valued writes must be isolated table walks.
This gives no isolation across logs or PEs and no value statement for
instruction fetches or table-walk reads. -/
theorem exec_val_ttw (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) (hc : CoveredTTW armCls log)
    (hr : ∀ e ∈ log, InRange e) (i : Fin (bytesOfLog armCls log m 0 0).length) :
    evVal (memFn m) (.inl i) = (bytesOfLog armCls log m 0 0)[i].val :=
  toExec_val_ttw armCls log m hc hr i

end IsaWitness.Std.MemModel.Bridge
