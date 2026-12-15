/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Closure
public section
/-!
# MemReify: memory effects are the logged memory events (AX-bridge, D1589 P0)

A program is `MemReify` when, from every state and on every result (normal or error), it only
appends to the event log and its final memory is the initial memory with the appended `memWrite`
events replayed in order (`replayWrites`). Reads need no rule of their own: `sail_mem_read` logs
its request and reads the current memory, which is the replay of the earlier writes. This is the
bridge invariant between the Sail state's `mem` and the event structure of the axiomatic model.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- The final state of a run, ok or error. -/
@[expose] def finSt {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ s => s
  | .error _ s => s

/-- The byte updates of one write, in `writeBytes` order. -/
@[expose] def writeList (addr n : Nat) (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (addr + i.val, v.extractLsb' (8 * i.val) 8))

/-- The memory after one event: a `memWrite` with a value stores its bytes; every other event
leaves memory unchanged. -/
@[expose] def applyEvent (m : Std.ExtHashMap Nat (BitVec 8)) : Event → Std.ExtHashMap Nat (BitVec 8)
  | .memWrite pa size _ _ (some v) _ => (writeList pa size v).foldl (fun m p => m.insert p.1 p.2) m
  | _ => m

/-- Replay the writes of an event sequence. -/
@[expose] def replayWrites (es : List Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  es.foldl applyEvent m

/-- Events that may be logged on their own: everything but a memory write (a memory write is
logged only by `sail_mem_write`, together with its store). -/
@[expose] def soloEvent : Event → Bool
  | .memWrite .. => false
  | _ => true

/-- Memory effects are exactly the logged writes. -/
@[expose] def MemReify {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ delta : List Event, (finSt (p s)).events.toList = s.events.toList ++ delta ∧
    (finSt (p s)).mem = replayWrites delta s.mem

theorem replayWrites_append (a b : List Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    replayWrites (a ++ b) m = replayWrites b (replayWrites a m) := by
  simp [replayWrites, List.foldl_append]

theorem MemReify.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) :
    MemReify p := by
  intro s
  obtain ⟨e, m⟩ := same s
  exact ⟨[], by rw [e, List.append_nil], by rw [m]; rfl⟩

theorem mr_pure {α : Type} (a : α) : MemReify (pure a : M α) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_throw {α : Type} (e : Sail.Error ArmFull.exception) : MemReify (EStateM.throw e : M α) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_bind {α β : Type} (p : M α) (f : α → M β) (hp : MemReify p) (hf : ∀ a, MemReify (f a)) :
    MemReify (p >>= f) := by
  intro s
  obtain ⟨d1, e1, m1⟩ := hp s
  simp only [Bind.bind, EStateM.bind]
  revert e1 m1
  cases p s with
  | error e t => intro e1 m1; exact ⟨d1, e1, m1⟩
  | ok a t =>
    intro e1 m1
    obtain ⟨d2, e2, m2⟩ := hf a t
    refine ⟨d1 ++ d2, ?_, ?_⟩
    · change t.events.toList = _ at e1
      rw [e2, e1, List.append_assoc]
    · change t.mem = _ at m1
      rw [m2, m1, replayWrites_append]

theorem mr_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : MemReify (readReg r : M α) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    MemReify (writeReg r v : M PUnit) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_occ (n : Nat) : MemReify (occLabel n : M ChoiceLabel) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    MemReify (PreSail.chooseAt q l : M q.reflect) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_choose (q : Sail.Primitive) : MemReify (PreSail.choose q : M q.reflect) :=
  MemReify.of_same _ fun _ => ⟨rfl, rfl⟩

theorem mr_log (e : Event) (solo : soloEvent e = true) :
    MemReify (PreSail.logEvent e : M Unit) := by
  intro s
  refine ⟨[e], ?_, ?_⟩
  · simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, finSt]
  · cases e <;> first | rfl | (simp [soloEvent] at solo)

theorem mr_readBytes (size addr : Nat) : MemReify (PreSail.readBytes size addr : M _) := by
  apply MemReify.of_same
  intro s
  rcases PreSail.readBytes_state (ue := ArmFull.exception) size addr s with ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; exact ⟨rfl, rfl⟩
  · rw [miss]; exact ⟨rfl, rfl⟩

theorem mr_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    MemReify (PreSail.sail_mem_read req : M _) := by
  unfold PreSail.sail_mem_read
  exact mr_bind _ _ (mr_log _ rfl) fun _ => mr_bind _ _ (mr_readBytes _ _) fun _ => mr_pure _

/-- `forM` of byte inserts is a left fold of inserts. -/
theorem forM_insert (l : List (Nat × BitVec 8)) (s : St) :
    (List.forM l (fun p => (PreSail.writeByte p.1 p.2 : M PUnit))) s =
      .ok PUnit.unit {s with mem := l.foldl (fun m p => m.insert p.1 p.2) s.mem} := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => exact ih {s with mem := s.mem.insert p.1 p.2}

theorem mr_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    MemReify (PreSail.sail_mem_write req : M _) := by
  intro s
  refine ⟨[.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag], ?_⟩
  unfold PreSail.sail_mem_write
  cases hv : req.value with
  | none =>
    simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bind,
      EStateM.bind, pure, EStateM.pure, finSt, replayWrites, applyEvent]
  | some v =>
    simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind]
    rw [forM_insert]
    simp [pure, EStateM.pure, finSt, replayWrites, applyEvent, writeList]

theorem mr_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α)
    (hp : MemReify p) (hh : ∀ e, MemReify (h e)) : MemReify (EStateM.tryCatch p h) := by
  intro s
  obtain ⟨d1, e1, m1⟩ := hp s
  simp only [EStateM.tryCatch]
  revert e1 m1
  cases p s with
  | ok a t => intro e1 m1; exact ⟨d1, e1, m1⟩
  | error e t =>
    intro e1 m1
    change ∃ delta, (finSt (h e t)).events.toList = s.events.toList ++ delta ∧
      (finSt (h e t)).mem = replayWrites delta s.mem
    obtain ⟨d2, e2, m2⟩ := hh e t
    refine ⟨d1 ++ d2, ?_, ?_⟩
    · change t.events.toList = _ at e1
      rw [e2, e1, List.append_assoc]
    · change t.mem = _ at m1
      rw [m2, m1, replayWrites_append]

/-- `MemReify` is closed under every rule; memory writes appear only through `sail_mem_write`. -/
theorem memReifyClosed : ClosedOnMem @MemReify (fun e => soloEvent e = true) where
  pure := mr_pure
  bind := mr_bind
  throw := mr_throw
  readReg := mr_readReg
  logEvent := mr_log
  occLabel := mr_occ
  chooseAt := mr_chooseAt
  choose := mr_choose
  memRead := mr_memRead
  memWrite := mr_memWrite
  tryCatch := mr_tryCatch
  writeReg := mr_writeReg

end IsaWitness.Std.MemModel.Bridge
