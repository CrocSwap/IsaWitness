/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.AsyncProjectionExact
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [pw : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]


theorem async_alias_value {s t : State} {x : BitVec 64} {p : Nat} {v : BitVec 8}
    (cfg : cfgAt t x = cfgAt s x) (mem : t.mem = s.mem.insert p v)
    (away : ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, p ≠ a + i)
    (pa : el0ReadPA? s x = some p) (ram : isMMIO p = false) :
    el0ReadByte? t x = some v := by
  have h := async_projection_exact (ws := [(p, v)]) x cfg mem
    (by intro w hw; rw [List.mem_singleton] at hw; subst w; exact away)
  simpa [pa, ram, lastPhysical] using h

omit sl in
theorem async_alias [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {p : Nat} {v : BitVec 8} (regs : t.regs = s.regs)
    (mem : t.mem = s.mem.insert p v)
    (away : ∀ x c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, p ≠ a + i)
    (aliases : List (BitVec 64)) (covers : ∀ x, el0ReadPA? s x = some p → x ∈ aliases) :
    ∀ x ∉ aliases, el0ReadByte? t x = el0ReadByte? s x := by
  intro x hx
  apply async_read_outside_writes (ws := [(p, v)]) x regs mem
  · simpa using away x
  · simpa using (fun eq => hx (covers x eq) : el0ReadPA? s x ≠ some p)

omit sl in
theorem async_outside_range [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {ws : List (Nat × BitVec 8)} {lo hi : Nat}
    (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (inside : ∀ w ∈ ws, lo ≤ w.1 ∧ w.1 < hi)
    (x : BitVec 64)
    (away : ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, a + 8 ≤ lo ∨ hi ≤ a)
    (byte : ∀ p, el0ReadPA? s x = some p → p < lo ∨ hi ≤ p) :
    el0ReadByte? t x = el0ReadByte? s x := by
  apply async_read_outside_writes x regs mem
  · intro w hw c hc a ha i hi
    have := inside w hw
    have := away c hc a ha
    omega
  · intro w hw hp
    have := inside w hw
    have := byte _ hp
    omega

end IsaWitness.Cycle.Proof.User.Translation
