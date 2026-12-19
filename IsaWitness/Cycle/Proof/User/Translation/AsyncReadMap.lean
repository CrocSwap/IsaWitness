/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.AsyncReadOutside
public import IsaWitness.Cycle.Proof.User.Translation.ReadMap
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false


variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

theorem async_read_map {s t : State} {ws : List (Nat × BitVec 8)}
    (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (visible : ∀ w ∈ ws, ∃ x, Translate.el0ReadPA? s x = some w.1)
    (dis : ReadDescDisjoint s) :
    ReadDescDisjoint t ∧ (∀ P, ReadPAInjOn s P → ReadPAInjOn t P) ∧
    ∀ x, (∀ w ∈ ws, Translate.el0ReadPA? s x ≠ some w.1) →
      el0ReadByte? t x = el0ReadByte? s x := by
  have cfg := fun x => ft.cfgAt_regs_only s t x regs
  have away : ∀ x, ∀ w ∈ ws, ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, w.1 ≠ a + i := by
    intro x w hw c hc
    obtain ⟨y, hy⟩ := visible w hw
    exact dis y x c w.1 hc hy
  have keep : ∀ x c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i) := by
    intro x c hc a ha i hi
    rw [mem]
    exact fold_bytes_outside ws s.mem (fun w hw => away x w hw c hc a ha i hi)
  have eq (x) : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?
    cases hc : cfgAt s x with
    | none => simp [cfg, hc]
    | some c => simp [cfg, hc, async_translate keep hc ⟨false, true, false, true⟩]
  refine ⟨?_, ?_, ?_⟩
  · intro x y c p hc hp a ha
    rw [eq] at hp
    rw [cfg] at hc
    rw [async_translate keep hc] at ha
    exact dis x y c p hc hp a ha
  · intro P h x hx y p px py
    rw [eq] at px py
    exact h x hx y p px py
  · intro x hx
    apply async_read_outside_writes x regs mem (away x)
    intro w hw he
    apply hx w hw
    unfold Translate.el0ReadPA?
    unfold el0ReadPA? readAccess at he
    cases hc : cfgAt s x <;> simp [hc] at he ⊢
    obtain ⟨u, hu⟩ := he
    rw [hu]
    rfl

end IsaWitness.Cycle.Proof.User.Translation
