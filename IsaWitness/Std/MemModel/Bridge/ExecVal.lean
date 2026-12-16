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

theorem bReplay_reads (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) :
    bReplay f (bytesOfAccess false l k acc inst) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    simp only [bytesOfAccess, List.map_cons, bReplay, List.foldl_cons] at ih ⊢; exact ih f

theorem bReplay_writes (m : Std.ExtHashMap Nat (BitVec 8)) (l : List (Nat × BitVec 8))
    (hl : ∀ p ∈ l, p.1 < 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) :
    bReplay (memFn m) (bytesOfAccess true l k acc inst) =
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

theorem GoodFrom.writes (f : Addr → BitVec 8) (l : List (Nat × BitVec 8))
    (k : Explicit_access_kind) (acc inst : Nat) :
    GoodFrom f (bytesOfAccess true l k acc inst) := by
  intro j h hr; simp [bytesOfAccess] at hr

theorem GoodFrom.reads (m : Std.ExtHashMap Nat (BitVec 8)) (pa size : Nat)
    (hr : pa + size ≤ 2 ^ 64) (k : Explicit_access_kind) (acc inst : Nat) :
    GoodFrom (memFn m) (bytesOfAccess false (readList m pa size) k acc inst) := by
  intro j h _
  have hj : j < size := by simpa [bytesOfAccess, readList] using h
  have ht : bReplay (memFn m) ((bytesOfAccess false (readList m pa size) k acc inst).take j) =
      memFn m := by
    rw [bytesOfAccess, ← List.map_take, ← bytesOfAccess, bReplay_reads]
  rw [ht]
  simp [bytesOfAccess, readList, memFn, toNat_ofNat_lt (show pa + j < 2 ^ 64 by omega)]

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

/-- Main lemma: every read byte of `bytesOfLog cls log m` holds the replay of the byte writes
before it, on `memFn m`. -/
theorem goodFrom_bytesOfLog : ∀ (log : List (Sail.ConcurrencyInterfaceV1.Event))
    (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat),
    (∀ e ∈ log, Covered cls e) → (∀ e ∈ log, InRange e) →
    GoodFrom (memFn m) (bytesOfLog cls log m acc inst)
  | [], _, _, _, _, _ => fun j h => absurd h (by simp [bytesOfLog])
  | e :: es, m, acc, inst, hc, hr => by
    have hc' : ∀ e ∈ es, Covered cls e := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hr' : ∀ e ∈ es, InRange e := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hce := hc e (List.mem_cons_self ..)
    have hre := hr e (List.mem_cons_self ..)
    have same : ∀ acc inst, applyEvent m e = m →
        GoodFrom (memFn m) (bytesOfLog cls es (applyEvent m e) acc inst) := by
      intro acc inst h; rw [h]; exact goodFrom_bytesOfLog es m acc inst hc' hr'
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u => exact goodFrom_bytesOfLog es m acc (inst + 1) hc' hr'
      | _ =>
        simp only [bytesOfLog]
        split
        · refine GoodFrom.append (GoodFrom.reads m pa size hre _ _ _) ?_
          rw [bReplay_reads]; exact goodFrom_bytesOfLog es m _ _ hc' hr'
        · exact goodFrom_bytesOfLog es m _ _ hc' hr'
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact same acc inst rfl
      | some v =>
        simp only [bytesOfLog]
        split
        · refine GoodFrom.append (GoodFrom.writes _ _ _ _ _) ?_
          rw [bReplay_writes m _ (writeList_lt pa size v hre),
            ← applyEvent_write m pa size va kd v tag]
          exact goodFrom_bytesOfLog es _ _ _ hc' hr'
        · rename_i hn; simp [Covered, hn] at hce
    | _ => exact same acc inst rfl

/-- **Read-value faithfulness.** In the candidate execution of a covered, in-range log run from
memory `m`, every event's value (for a read: the value of the write it reads from) is the byte
Sail wrote or read. -/
theorem toExec_val (log : List (Sail.ConcurrencyInterfaceV1.Event))
    (m : Std.ExtHashMap Nat (BitVec 8)) (hc : ∀ e ∈ log, Covered cls e)
    (hr : ∀ e ∈ log, InRange e) (i : Fin (bytesOfLog cls log m 0 0).length) :
    evVal (memFn m) (.inl i) = (bytesOfLog cls log m 0 0)[i].val := by
  by_cases hw : (bytesOfLog cls log m 0 0)[i].isWrite = true
  · simp only [evVal, hw, if_true]
  · have hw : (bytesOfLog cls log m 0 0)[i].isWrite = false := by simpa using hw
    rw [evVal_read _ i hw]
    exact goodFrom_bytesOfLog cls log m 0 0 hc hr i i.isLt hw

end IsaWitness.Std.MemModel.Bridge.Thread
