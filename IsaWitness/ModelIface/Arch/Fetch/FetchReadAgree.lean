/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.V22

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# An EL0 instruction fetch and an EL0 data read of one address reach the same byte

`Translate.translate` walks the tables independently of the access: the access decides only the
range check, the
attributes, and which permission / alignment faults are added. The single successful result
(`okResult`) is the
`okAlt` of the walk for both accesses: same output address, and the same leaf update (`AF`; the
dirty state moves
only for a write). So when both the fetch and the data read of `va` succeed, they reach the same
physical address
with the same update, and `el0FetchByte?` and `el0ReadByte?` agree (census A44, the L1 half: "a
successful fetch
reads the data-view byte").
-/

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

omit hMF in
/-- The access an EL0 data read makes (as in `el0ReadByte?`). -/
def readAccess : Access := { fetch := false, read := true, write := false, aligned := true }

/-- `okResult` succeeds exactly on a single successful alternative. -/
theorem okResult_some {r : Result} {p : Nat} {u : Option LeafUpdate} (h : okResult r = some (p, u))
    :
    ∃ (at' : Attrs) (nG gp : Bool), r.alts = [{ outcome := .ok p at' nG gp, update := u }] := by
  unfold okResult at h
  rcases hr : r.alts with _ | ⟨⟨o, u'⟩, _ | ⟨y, l⟩⟩
  · simp [hr] at h
  · cases o with
    | ok pa at' nG gp =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨at', nG, gp, rfl⟩
    | fault k l => simp [hr] at h
  · simp [hr] at h

/-- Successful fetch and data-read translations of one address agree on the physical address and the
  leaf update. -/
theorem okResult_fetch_read (c : Cfg) (m : PhysMem) (va : BitVec 64) {p₁ p₂ : Nat} {u₁ u₂ : Option
    LeafUpdate}
    (h₁ : okResult (translate c m fetchAccess va) = some (p₁, u₁))
    (h₂ : okResult (translate c m readAccess va) = some (p₂, u₂)) :
    p₁ = p₂ ∧ u₁ = u₂ := by
  obtain ⟨a₁, n₁, g₁, e₁⟩ := okResult_some h₁
  obtain ⟨a₂, n₂, g₂, e₂⟩ := okResult_some h₂
  unfold translate at e₁ e₂
  split at e₁
  · simp at e₁
  split at e₂
  · simp at e₂
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨reads, _ | ⟨level, a, d, t⟩⟩ <;>
    simp only [hw] at e₁ e₂
  · simp at e₁
  · simp only [fetchAccess, readAccess] at e₁ e₂
    cases hx : (c.el0Perms t d.toNat).x <;> cases hr : (c.el0Perms t d.toNat).r <;>
      cases hdev : (c.attrs { fetch := true, read := false, write := false, aligned := true }
          d.toNat).device <;>
      cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;> simp_all

/-- **A successful EL0 fetch reads the data-view byte**: where both the instruction fetch and the
data read of `va`
give a byte, they give the same byte. -/
theorem el0FetchByte_eq_read {s : State} {va : BitVec 64} {b b' : BitVec 8}
    (hf : el0FetchByte? s va = some b) (hr : el0ReadByte? s va = some b') : b = b' := by
  unfold el0FetchByte? at hf
  unfold el0ReadByte? at hr
  rcases hc : cfgAt s va with _ | c
  · simp [hc] at hf
  rcases h1 : okResult (translate c (memOf s) fetchAccess va) with _ | ⟨p₁, u₁⟩
  · simp [hc, h1] at hf
  rcases h2 : okResult (translate c (memOf s) readAccess va) with _ | ⟨p₂, u₂⟩
  · simp only [readAccess] at h2
    simp [hc, h2] at hr
  · obtain ⟨rfl, rfl⟩ := okResult_fetch_read c (memOf s) va h1 h2
    simp only [readAccess] at h2
    simp [hc, h1] at hf
    simp [hc, h2] at hr
    simp_all
