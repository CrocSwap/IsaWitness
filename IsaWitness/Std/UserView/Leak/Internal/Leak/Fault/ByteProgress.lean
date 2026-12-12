/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadFrame
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.CallBacking
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
private def progress (s : State) (va : BitVec 64) (w : Bool) {n : Nat} (v : BitVec (n*8))
    (i : Nat) (t : State) : Prop :=
  TakenInv s t ∧ EventsPrefix s t ∧ (∀ b, b ∈ runBytes s t ↔ VaRange w va i b) ∧
    ∀ q : BitVec 64, q.toNat < 2^55 → ∀ p, el0ReadPA? s q = some p →
      t.mem.get? p = if w = true ∧ va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + i then
        some (v.extractLsb' (8 * (q.toNat - va.toNat)) 8) else s.mem.get? p

private theorem start (s : State) (va : BitVec 64) (w : Bool) {n : Nat} (v : BitVec (n*8)) :
    progress s va w v 0 s := by
  refine ⟨takenInv_refl s, EventsPrefix.refl s, ?_, ?_⟩
  · have nil : eventDelta s s = [] := eventDelta_of_append (by simp)
    intro b
    simp [runBytes, nil, dataVATraceV2, traceBytes, VaRange]
  · intro q _ _ _
    rw [ite_eq_right (by omega)]

variable {s t u : State} {va : BitVec 64} {w : Bool} {n i : Nat} {v : BitVec (n*8)}

private theorem carry (h : progress s va w v i t)
    (hm : u.mem = t.mem) (ht : u.tags = t.tags) (he : u.events = t.events) :
    progress s va w v i u := by
  obtain ⟨inv, ⟨d, hd⟩, tr, mem⟩ := h
  refine ⟨takenInv_congr hm ht inv, ⟨d, by rw [he, hd]⟩, ?_, ?_⟩
  · unfold runBytes eventDelta
    rw [he]
    exact tr
  · rw [hm]
    exact mem

private theorem log_step (h : progress s va w v i t) (p : EventsPrefix t u)
    (one : dataVATraceV2 (eventDelta t u) = [(some (va + BitVec.ofNat 64 i).toNat, 1, w)]) :
    ∀ b, b ∈ runBytes s u ↔ VaRange w va (i+1) b := by
  intro b
  have eq : runBytes s u = runBytes s t ++ traceBytes [(some (va + BitVec.ofNat 64 i).toNat, 1, w)] := by
    unfold runBytes
    rw [h.2.1.eventDelta_append p, dataVATraceV2_append, one]
    simp only [traceBytes, List.flatMap_append]
  rw [eq, List.mem_append, h.2.2.1, traceBytes_one]
  constructor
  · rintro (⟨d,j,hj,e⟩ | ⟨d,j,hj,e⟩)
    · exact ⟨d, j, by omega, e⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨d, i, by omega, by simpa using e⟩
  · rintro ⟨d,j,hj,e⟩
    by_cases j = i
    · subst j
      exact .inr ⟨d, 0, by decide, by simpa using e⟩
    · exact .inl ⟨d, j, by omega, e⟩

private theorem finish {c : Cfg} {a : Access} {x : BitVec 64} (h : progress s va w v i t)
    (sep : DescDisjoint s) (cfg : cfgAt s x = some c) (nf : a.fetch = false)
    (same : ∀ q, cfgAt u q = cfgAt s q) (p : EventsPrefix t u) (tr : dataVATraceV2 (eventDelta t u) = [])
    {alt : Alt} (ha : alt ∈ (translate c (memOf t) a x).alts)
    (mem : u.mem = applyUpdate c.ee t.mem alt.update) :
    EventsPrefix s u ∧ (∀ b, b ∈ runBytes s u ↔ b ∈ accBytes [(w, va, i)]) ∧
    ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? u q = some b →
      if w = true ∧ va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + i then
        v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b := by
  refine ⟨h.2.1.trans p, ?_, ?_⟩
  · intro b
    rw [runBytes, h.2.1.eventDelta_append p, dataVATraceV2_append, tr, List.append_nil, accBytes_one]
    exact h.2.2.1 b
  · intro q ql b seen
    obtain ⟨pa, addr, found, old⟩ := fault_update_frame h.1 sep cfg nf ha mem (same q) seen
    rw [h.2.2.2 q ql pa addr] at found
    split at found
    · rename_i yes
      rw [ite_eq_left yes]
      exact Option.some.inj found
    · rename_i no
      rw [ite_eq_right no]
      exact old.trans found
end IsaWitness.Std.Leak
