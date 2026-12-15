/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.MemReify
public section
/-!
# ReadLogged: a run reads memory only through logged reads (AX-bridge, D1589)

`ReadLogged p`: `p` is `MemReify`, and running `p` from the same state with any other memory that
agrees with the actual memory on the bytes of every logged `memRead` (at the time of that read,
i.e. after the earlier logged writes) gives the same result value and the same final state up to
memory, whose final memory is the replay of the same writes. With `MemReify` this says the memory
is observed and changed only through the logged memory events.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

abbrev Mem := Std.ExtHashMap Nat (BitVec 8)

/-- Two memories agree on the bytes of every read of `es`, each read taken after the earlier
writes. -/
@[expose] def ReadsAgree : Mem → Mem → List Event → Prop
  | _, _, [] => True
  | m1, m2, e :: es =>
    (match e with
      | .memRead pa n _ _ _ => ∀ i, i < n → m1.get? (pa + i) = m2.get? (pa + i)
      | _ => True) ∧ ReadsAgree (applyEvent m1 e) (applyEvent m2 e) es

/-- A result with its state's memory replaced. -/
@[expose] def withMem {α : Type} (m : Mem) : EStateM.Result (Sail.Error ArmFull.exception) St α →
    EStateM.Result (Sail.Error ArmFull.exception) St α
  | .ok a t => .ok a {t with mem := m}
  | .error e t => .error e {t with mem := m}

/-- The events a run appended. -/
@[expose] def newEvents {α : Type} (s : St)
    (r : EStateM.Result (Sail.Error ArmFull.exception) St α) :
    List Event :=
  (finSt r).events.toList.drop s.events.size

@[expose] def ReadLogged {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ (s : St) (m : Mem), ReadsAgree s.mem m (newEvents s (p s)) →
    p {s with mem := m} = withMem (replayWrites (newEvents s (p s)) m) (p s)

theorem readsAgree_append : ∀ (a b : List Event) (m1 m2 : Mem),
    ReadsAgree m1 m2 (a ++ b) ↔
      ReadsAgree m1 m2 a ∧ ReadsAgree (replayWrites a m1) (replayWrites a m2) b
  | [], b, m1, m2 => by simp [ReadsAgree, replayWrites]
  | e :: a, b, m1, m2 => by
    simp only [List.cons_append, ReadsAgree]
    rw [readsAgree_append a b]
    simp [replayWrites, and_assoc]

theorem newEvents_of {α : Type} {s : St} {r : EStateM.Result (Sail.Error ArmFull.exception) St α}
    {d : List Event} (h : (finSt r).events.toList = s.events.toList ++ d) : newEvents s r = d := by
  unfold newEvents
  rw [h, ← Array.length_toList, List.drop_left]

theorem finSt_withMem {α : Type} (m : Mem)
    (r : EStateM.Result (Sail.Error ArmFull.exception) St α) :
    finSt (withMem m r) = {finSt r with mem := m} := by
  cases r <;> rfl

/-- A run that leaves memory and events alone and ignores memory. -/
theorem ReadLogged.of_pure {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem)
    (ignore : ∀ (s : St) (m : Mem), p {s with mem := m} = withMem m (p s)) : ReadLogged p := by
  refine ⟨MemReify.of_same p same, fun s m _ => ?_⟩
  have h : newEvents s (p s) = [] := newEvents_of (d := []) (by rw [(same s).1, List.append_nil])
  rw [h]
  exact ignore s m

theorem rl_pure {α : Type} (a : α) : ReadLogged (pure a : M α) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    ReadLogged (EStateM.throw e : M α) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : ReadLogged (readReg r : M α) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    ReadLogged (writeReg r v : M PUnit) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_occ (n : Nat) : ReadLogged (occLabel n : M ChoiceLabel) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    ReadLogged (PreSail.chooseAt q l : M q.reflect) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem rl_choose (q : Sail.Primitive) : ReadLogged (PreSail.choose q : M q.reflect) :=
  ReadLogged.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem bind_ok {α β : Type} {p : M α} {f : α → M β} {s : St} {a : α} {t : St}
    (h : p s = .ok a t) : (p >>= f) s = f a t := by
  show EStateM.bind p f s = _
  simp only [EStateM.bind, h]

theorem bind_err {α β : Type} {p : M α} {f : α → M β} {s : St} {e : Sail.Error ArmFull.exception}
    {t : St} (h : p s = .error e t) : (p >>= f) s = .error e t := by
  show EStateM.bind p f s = _
  simp only [EStateM.bind, h]

theorem try_ok {α : Type} {p : M α} {g : Sail.Error ArmFull.exception → M α} {s : St} {a : α}
    {t : St} (h : p s = .ok a t) : EStateM.tryCatch p g s = .ok a t := by
  simp only [EStateM.tryCatch, h]

theorem try_err {α : Type} {p : M α} {g : Sail.Error ArmFull.exception → M α} {s : St}
    {e : Sail.Error ArmFull.exception} {t : St} (h : p s = .error e t) :
    EStateM.tryCatch p g s = g e t := by
  simp only [EStateM.tryCatch, h]
  rfl

theorem rl_bind {α β : Type} (p : M α) (f : α → M β) (hp : ReadLogged p)
    (hf : ∀ a, ReadLogged (f a)) : ReadLogged (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s m agree => ?_⟩
  obtain ⟨d1, e1, m1⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨e, t⟩
  · rw [hps] at e1 m1 n1
    change t.events.toList = _ at e1
    change t.mem = _ at m1
    obtain ⟨d2, e2, m2⟩ := (hf a).1 t
    have n2 : newEvents t (f a t) = d2 := newEvents_of e2
    have n12 : newEvents s (f a t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [bind_ok hps, n12] at agree
    have ⟨ag1, ag2⟩ := (readsAgree_append d1 d2 s.mem m).1 agree
    have h1 := hp.2 s m (by rw [hps, n1]; exact ag1)
    rw [hps, n1] at h1
    have h2 := (hf a).2 t (replayWrites d1 m) (by rw [n2, m1]; exact ag2)
    rw [bind_ok hps, bind_ok h1, n12, n2] at *
    rw [h2, replayWrites_append]
  · rw [hps] at n1
    have n1' :
        newEvents s (.error e t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
    rw [bind_err hps, n1'] at agree
    have h1 := hp.2 s m (by rw [hps, n1]; exact agree)
    rw [hps, n1] at h1
    rw [bind_err hps, bind_err h1, n1']
    rfl

theorem rl_tryCatch {α : Type} (p : M α) (g : Sail.Error ArmFull.exception → M α)
    (hp : ReadLogged p) (hg : ∀ e, ReadLogged (g e)) : ReadLogged (EStateM.tryCatch p g) := by
  refine ⟨mr_tryCatch p g hp.1 (fun e => (hg e).1), fun s m agree => ?_⟩
  obtain ⟨d1, e1, m1⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨e, t⟩
  · rw [hps] at n1
    rw [try_ok hps, n1] at agree
    have h1 := hp.2 s m (by rw [hps, n1]; exact agree)
    rw [hps, n1] at h1
    rw [try_ok hps, try_ok h1, n1]
    rfl
  · rw [hps] at e1 m1 n1
    change t.events.toList = _ at e1
    change t.mem = _ at m1
    obtain ⟨d2, e2, m2⟩ := (hg e).1 t
    have n2 : newEvents t (g e t) = d2 := newEvents_of e2
    have n12 : newEvents s (g e t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [try_err hps, n12] at agree
    have ⟨ag1, ag2⟩ := (readsAgree_append d1 d2 s.mem m).1 agree
    have h1 := hp.2 s m (by rw [hps, n1]; exact ag1)
    rw [hps, n1] at h1
    have h2 := (hg e).2 t (replayWrites d1 m) (by rw [n2, m1]; exact ag2)
    rw [try_err hps, try_err h1, n12]
    change g e {t with mem := replayWrites d1 m} = _
    rw [h2, n2, replayWrites_append]

theorem rl_log (e : Event) (solo : soloEvent e = true) :
    ReadLogged (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e solo, fun s m _ => ?_⟩
  have n : newEvents s (PreSail.logEvent e s) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [n]
  have r : replayWrites [e] m = m := by cases e <;> first | rfl | (simp [soloEvent] at solo)
  rw [r]
  rfl

theorem readByte_agree (addr : Nat) (s : St) (m : Mem) (h : s.mem.get? addr = m.get? addr) :
    (PreSail.readByte (ue := ArmFull.exception) addr : M _) {s with mem := m} =
      withMem m ((PreSail.readByte (ue := ArmFull.exception) addr : M _) s) := by
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rw [← h]
  cases s.mem.get? addr <;> rfl

theorem readByte_ok_agree {addr : Nat} {s : St} {m : Mem} {b : BitVec 8}
    (h : s.mem.get? addr = m.get? addr)
    (hb : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s = .ok b s) :
    (PreSail.readByte (ue := ArmFull.exception) addr : M _) {s with mem := m} =
      .ok b {s with mem := m} := by
  rw [readByte_agree addr s m h, hb]; rfl

theorem readByte_err_agree {addr : Nat} {s : St} {m : Mem} {e : Sail.Error ArmFull.exception}
    (h : s.mem.get? addr = m.get? addr)
    (he : (PreSail.readByte (ue := ArmFull.exception) addr : M _) s = .error e s) :
    (PreSail.readByte (ue := ArmFull.exception) addr : M _) {s with mem := m} =
      .error e {s with mem := m} := by
  rw [readByte_agree addr s m h, he]; rfl

/-- Reading `n` bytes from memories that agree on them gives the same result; the state is kept. -/
theorem readBytes_agree : ∀ (n addr : Nat) (s : St) (m : Mem),
    (∀ i, i < n → s.mem.get? (addr + i) = m.get? (addr + i)) →
    (PreSail.readBytes (ue := ArmFull.exception) n addr : M _) {s with mem := m} =
      withMem m ((PreSail.readBytes (ue := ArmFull.exception) n addr : M _) s)
  | 0, _, _, _, _ => rfl
  | 1, addr, s, m, h => by
    have h0 : s.mem.get? addr = m.get? addr := by simpa using h 0 (by omega)
    rw [PreSail.readBytes.eq_2]
    rcases PreSail.readByte_state (ue := ArmFull.exception) addr s with ⟨b, hb⟩ | ⟨e, he⟩
    · rw [bind_ok (readByte_ok_agree h0 hb), bind_ok hb]; rfl
    · rw [bind_err (readByte_err_agree h0 he), bind_err he]; rfl
  | k + 2, addr, s, m, h => by
    have h0 : s.mem.get? addr = m.get? addr := by simpa using h 0 (by omega)
    rw [PreSail.readBytes.eq_3 addr (k + 1) (by omega)]
    rcases PreSail.readByte_state (ue := ArmFull.exception) addr s with ⟨b, hb⟩ | ⟨e, he⟩
    · rw [bind_ok (readByte_ok_agree h0 hb), bind_ok hb]
      have rest := readBytes_agree (k + 1) (addr + 1) s m (fun i hi => by
        have := h (i + 1) (by omega); rwa [show addr + (i + 1) = addr + 1 + i by omega] at this)
      rcases PreSail.readBytes_state (ue := ArmFull.exception) (k + 1) (addr + 1) s with
        ⟨v, hv⟩ | ⟨e, he⟩
      · have hv' : (PreSail.readBytes (ue := ArmFull.exception) (k + 1) (addr + 1) : M _)
            {s with mem := m} = .ok v {s with mem := m} := by rw [rest, hv]; rfl
        rw [bind_ok hv', bind_ok hv]
        obtain ⟨bytes, bool⟩ := v
        rfl
      · have he' : (PreSail.readBytes (ue := ArmFull.exception) (k + 1) (addr + 1) : M _)
            {s with mem := m} = .error e {s with mem := m} := by rw [rest, he]; rfl
        rw [bind_err he', bind_err he]; rfl
    · rw [bind_err (readByte_err_agree h0 he), bind_err he]; rfl

theorem rl_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ReadLogged (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s m agree => ?_⟩
  let ev : Event := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  let s1 : St := {s with events := s.events.push ev}
  have log : (PreSail.logEvent ev : M Unit) s = .ok () s1 := rfl
  have log' : (PreSail.logEvent ev : M Unit) {s with mem := m} = .ok () {s1 with mem := m} := rfl
  have unf : ∀ x : St, (PreSail.sail_mem_read req : M _) x =
      ((PreSail.logEvent ev : M Unit) >>= fun _ =>
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
          fun v => pure (.Ok v)) x :=
    fun _ => rfl
  have nev : newEvents s ((PreSail.sail_mem_read req : M _) s) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memRead req s
    rw [newEvents_of e]
    rw [unf, bind_ok log] at e
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat s1 with
      ⟨v, hv⟩ | ⟨er, he⟩
    · rw [bind_ok hv] at e
      have : s1.events.toList = s.events.toList ++ d := e
      simpa [s1] using this.symm
    · rw [bind_err he] at e
      have : s1.events.toList = s.events.toList ++ d := e
      simpa [s1] using this.symm
  rw [nev] at agree ⊢
  have bytes : ∀ i, i < n → s1.mem.get? (req.pa.toNat + i) = m.get? (req.pa.toNat + i) := agree.1
  have rb := readBytes_agree n req.pa.toNat s1 m bytes
  rw [unf, unf, bind_ok log', bind_ok log]
  change _ = withMem (applyEvent m ev) _
  change _ = withMem m _
  rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat s1 with
    ⟨v, hv⟩ | ⟨er, he⟩
  · have hv' :
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) {s1 with mem := m} =
        .ok v {s1 with mem := m} := by rw [rb, hv]; rfl
    rw [bind_ok hv', bind_ok hv]; rfl
  · have he' :
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) {s1 with mem := m} =
        .error er {s1 with mem := m} := by rw [rb, he]; rfl
    rw [bind_err he', bind_err he]; rfl

theorem rl_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ReadLogged (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s m _ => ?_⟩
  let ev : Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have nev : newEvents s ((PreSail.sail_mem_write req : M _) s) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memWrite req s
    rw [newEvents_of e]
    unfold PreSail.sail_mem_write at e
    cases hv : req.value with
    | none =>
      simp [hv, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind,
        EStateM.bind, pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
    | some v =>
      simp only [hv, PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet,
        EStateM.modifyGet, bind, EStateM.bind] at e
      rw [forM_insert] at e
      simp [pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
  rw [nev]
  unfold PreSail.sail_mem_write
  cases hv : req.value with
  | none =>
    simp [hv, ev, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      bind,
      EStateM.bind, pure, EStateM.pure, withMem, replayWrites, applyEvent]
  | some v =>
    simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind]
    rw [forM_insert, forM_insert]
    simp [ev, hv, pure, EStateM.pure, withMem, replayWrites, applyEvent, writeList]

theorem readLoggedClosed : ClosedOnMem @ReadLogged (fun e => soloEvent e = true) where
  pure := rl_pure
  bind := rl_bind
  throw := rl_throw
  readReg := rl_readReg
  logEvent := rl_log
  occLabel := rl_occ
  chooseAt := rl_chooseAt
  choose := rl_choose
  memRead := rl_memRead
  memWrite := rl_memWrite
  tryCatch := rl_tryCatch
  writeReg := rl_writeReg

end IsaWitness.Std.MemModel.Bridge
