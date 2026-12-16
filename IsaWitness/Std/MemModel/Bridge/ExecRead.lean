/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ReadLogged
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public section
/-!
# B3: a Sail read returns the replayed memory (reviewer-2 MED-1)

A `memRead` event carries no value, so `bytesOfLog` gives a read byte the byte of the memory at
that point of the log (`readList`), i.e. the run's initial memory with the earlier logged writes
replayed. This module proves that this is the value the run's read returned:

* `sail_mem_read_ok`: a successful `sail_mem_read` logs its `memRead`, keeps the memory, and
  returns the bytes `readList` gives for the current memory (all present: a missing byte makes
  `readBytes` throw).
* `read_after`: for a `MemReify` prefix `q` run from `s`, a read following it returns
  `readList (replayWrites d s.mem)`, where `d` are the events `q` logged: the bytes of
  `bytesOfLog` for that read (`bytesOfLog_append`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false

theorem readByte_ok {addr : Nat} {s t : St} {b : BitVec 8}
    (h : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s = .ok b t) :
    t = s ∧ s.mem.get? addr = some b := by
  revert h
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? addr with
  | none => intro h; cases h
  | some c => intro h; cases h; exact ⟨rfl, rfl⟩

theorem extract_append_lo {k : Nat} (x : BitVec k) (b : BitVec 8) :
    (HAppend.hAppend x b : BitVec (k + 8)).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_append, hi]

theorem extract_append_hi {k : Nat} (x : BitVec k) (b : BitVec 8) (j : Nat) :
    (HAppend.hAppend x b : BitVec (k + 8)).extractLsb' (8 * (j + 1)) 8 =
      x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [show ¬ (8 * (j + 1) + i < 8) by omega, show 8 * (j + 1) + i - 8 = 8 * j + i by omega]

/-- A successful `readBytes` keeps the state and returns the bytes of memory, byte `i` at
`addr + i`. -/
theorem readBytes_ok : ∀ (n addr : Nat) (s t : St) (v : BitVec (8 * n) × Option Bool),
    (PreSail.readBytes (ue := ArmFull.exception) n addr : M _) s = .ok v t →
    t = s ∧ ∀ i, i < n → s.mem.get? (addr + i) = some (v.1.extractLsb' (8 * i) 8)
  | 0, _, _, _, _, h => by cases h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | 1, addr, s, t, v, h => by
    rw [PreSail.readBytes.eq_2] at h
    rcases PreSail.readByte_state (ue := ArmFull.exception) addr s with ⟨b, hb⟩ | ⟨e, he⟩
    · rw [bind_ok hb] at h
      cases h
      obtain ⟨-, hg⟩ := readByte_ok hb
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using hg
    · rw [bind_err he] at h; cases h
  | k + 2, addr, s, t, v, h => by
    rw [PreSail.readBytes.eq_3 addr (k + 1) (by omega)] at h
    rcases PreSail.readByte_state (ue := ArmFull.exception) addr s with ⟨b, hb⟩ | ⟨e, he⟩
    · rw [bind_ok hb] at h
      obtain ⟨-, hg⟩ := readByte_ok hb
      rcases PreSail.readBytes_state (ue := ArmFull.exception) (k + 1) (addr + 1) s with
        ⟨w, hw⟩ | ⟨e, he⟩
      · rw [bind_ok hw] at h
        obtain ⟨bytes, bool⟩ := w
        cases h
        obtain ⟨-, ih⟩ := readBytes_ok (k + 1) (addr + 1) s s _ hw
        refine ⟨rfl, fun i hi => ?_⟩
        rcases i with _ | j
        · simpa [extract_append_lo] using hg
        · have := ih j (by omega)
          rw [show addr + 1 + j = addr + (j + 1) by omega] at this
          simpa [extract_append_hi] using this
      · rw [bind_err he] at h; cases h
    · rw [bind_err he] at h; cases h

theorem readList_of_get {m : Std.ExtHashMap Nat (BitVec 8)} {pa n : Nat} {x : BitVec (8 * n)}
    (h : ∀ i, i < n → m.get? (pa + i) = some (x.extractLsb' (8 * i) 8)) :
    readList m pa n = List.ofFn (fun i : Fin n => (pa + i.val, x.extractLsb' (8 * i.val) 8)) := by
  apply List.ext_getElem (by simp [readList])
  intro i h1 _
  have hi : i < n := by simpa [readList] using h1
  have := h i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at this
  simp [readList, Std.ExtHashMap.getD_eq_getD_getElem?, this]

/-- A successful `sail_mem_read` logs its `memRead`, keeps the memory, and returns the bytes
`readList` gives for the current memory, all present. -/
theorem sail_mem_read_ok {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (s t : St)
    (r : Result (BitVec (8 * n) × Option Bool) Arch.abort)
    (h : (PreSail.sail_mem_read req : M _) s = .ok r t) :
    t.events = s.events.push
        (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) ∧
      t.mem = s.mem ∧ ∃ v, r = .Ok v ∧
      (∀ i, i < n → (s.mem.get? (req.pa.toNat + i)).isSome) ∧
      readList s.mem req.pa.toNat n =
        List.ofFn (fun i : Fin n => (req.pa.toNat + i.val, v.1.extractLsb' (8 * i.val) 8)) := by
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  let s1 : St := {s with events := s.events.push ev}
  have log : (PreSail.logEvent ev : M Unit) s = .ok () s1 := rfl
  have unf : (PreSail.sail_mem_read req : M _) s =
      ((PreSail.logEvent ev : M Unit) >>= fun _ =>
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
          fun v => pure (.Ok v)) s := rfl
  rw [unf, bind_ok log] at h
  rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat s1 with
    ⟨v, hv⟩ | ⟨er, he⟩
  · rw [bind_ok hv] at h
    injection h with h1 h2
    subst h1 h2
    obtain ⟨-, hg⟩ := readBytes_ok n req.pa.toNat s1 s1 v hv
    exact ⟨rfl, rfl, v, rfl, fun i hi => by
        have := hg i hi; exact Option.isSome_iff_exists.2 ⟨_, this⟩,
      readList_of_get hg⟩
  · rw [bind_err he] at h; cases h

/-- **The Sail-read link.** After a `MemReify` prefix `q` run from `s`, which logs `d`, a
successful read returns `readList (replayWrites d s.mem)`: the memory of the run at that point is
the replay of the earlier logged events. -/
theorem read_after {α : Type} {n vasize pa_size : Nat} {ts : Type} (q : M α) (hq : MemReify q)
    (req : α → Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (s u : St)
    (r : Result (BitVec (8 * n) × Option Bool) Arch.abort)
    (h : (q >>= fun a => PreSail.sail_mem_read (req a)) s = .ok r u) :
    ∃ a t d, q s = .ok a t ∧ t.events.toList = s.events.toList ++ d ∧
      u.events = t.events.push
        (.memRead (req a).pa.toNat n ((req a).va.map (·.toNat)) (req a).access_kind
          (req a).tag) ∧
      ∃ v, r = .Ok v ∧ readList (replayWrites d s.mem) (req a).pa.toNat n =
        List.ofFn (fun i : Fin n =>
          ((req a).pa.toNat + i.val, v.1.extractLsb' (8 * i.val) 8)) := by
  obtain ⟨d, he, hm⟩ := hq s
  revert he hm
  cases hqs : q s with
  | error e t => intro _ _; rw [bind_err hqs] at h; cases h
  | ok a t =>
    intro he hm
    rw [bind_ok hqs] at h
    obtain ⟨hev, -, v, hr, -, hl⟩ := sail_mem_read_ok (req a) t u r h
    refine ⟨a, t, d, rfl, he, hev, v, hr, ?_⟩
    have : t.mem = replayWrites d s.mem := hm
    rw [← this]; exact hl

/-- `bytesOfLog` of a split log: the second part is run from the replayed memory. -/
theorem bytesOfLog_append (cls : AccCls) : ∀ (d es : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat), ∃ acc' inst',
    bytesOfLog cls (d ++ es) m acc inst =
      bytesOfLog cls d m acc inst ++ bytesOfLog cls es (replayWrites d m) acc' inst'
  | [], es, m, acc, inst => ⟨acc, inst, by simp [bytesOfLog, replayWrites]⟩
  | e :: d, es, m, acc, inst => by
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u =>
        obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es m acc (inst + 1)
        exact ⟨a, i, by simp only [List.cons_append, bytesOfLog]; exact h⟩
      | _ =>
        simp only [List.cons_append, bytesOfLog]
        split
        · obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es m (acc + 1) inst
          exact ⟨a, i, by rw [h, List.append_assoc]; rfl⟩
        · obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es m acc inst
          exact ⟨a, i, by rw [h]; rfl⟩
    | memWrite pa size va kd val tag =>
      cases val with
      | none =>
        obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es m acc inst
        exact ⟨a, i, by simp only [List.cons_append, bytesOfLog]; exact h⟩
      | some v =>
        simp only [List.cons_append, bytesOfLog]
        split
        · obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es (applyEvent m _) (acc + 1) inst
          exact ⟨a, i, by rw [h, List.append_assoc]; rfl⟩
        · obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es (applyEvent m _) acc inst
          exact ⟨a, i, by rw [h]; rfl⟩
    | _ =>
      obtain ⟨a, i, h⟩ := bytesOfLog_append cls d es m acc inst
      exact ⟨a, i, by simp only [List.cons_append, bytesOfLog]; exact h⟩

end IsaWitness.Std.MemModel.Bridge.Thread
