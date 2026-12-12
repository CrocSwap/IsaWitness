/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.Defs

public import IsaWitness.Std.Arch.Fetch.FetchReadAgree
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk


open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- The address passes the data range check and any selected leaf permits an EL0 read.
No existence of a mapping or of physical bytes is required. -/
@[expose] def ReadableLeaf (s : State) (va : BitVec 64) : Prop :=
  ∀ c, cfgAt s va = some c →
    c.vaOutOfRange readAccess va = false ∧
    ∀ reads l a d t, c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = (reads, .ok (l, a, d, t)) →
      (c.el0Perms t d.toNat).r = true

theorem ReadableLeaf.fetch_read {s : State} {va : BitVec 64} (h : ReadableLeaf s va)
    {b : BitVec 8} (hf : el0FetchByte? s va = some b) : el0ReadByte? s va = some b := by
  unfold el0FetchByte? at hf
  unfold el0ReadByte?
  rcases hc : cfgAt s va with _ | c
  · simp [hc] at hf
  rcases h1 : okResult (translate c (memOf s) fetchAccess va) with _ | ⟨p, u⟩
  · simp [hc, h1] at hf
  obtain ⟨hr, hp⟩ := h c hc
  have h2 : okResult (translate c (memOf s) readAccess va) = some (p, u) := by
    obtain ⟨at', ng, gp, e⟩ := okResult_some h1
    unfold translate at e ⊢
    split at e
    · simp at e
    next hgate =>
      have hg : (c.epd || c.vaOutOfRange readAccess va || c.e0pd) = false := by
        simp only [Bool.or_eq_true, not_or] at hgate
        simp [hr, hgate]
      rw [if_neg (by simp [hg])]
      rcases hw : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with ⟨reads, _ | ⟨level, a, d, t⟩⟩
      · simp [hw] at e
      · have hh := hp _ _ _ _ _ hw
        simp only [hw, fetchAccess] at e
        cases hx : (c.el0Perms t d.toNat).x <;>
          cases hd : (c.attrs fetchAccess d.toNat).device <;>
          cases ha : c.ha <;> cases hb : d.toNat.testBit 10 <;>
          simp [fetchAccess] at hd <;>
          simp [hx, hd, ha, hb] at e <;>
          simp_all [okResult, readAccess, fetchAccess]
  simp only [readAccess] at h2
  simp [hc, h1] at hf
  simpa [h2] using hf

end
end IsaWitness.Std.Release
