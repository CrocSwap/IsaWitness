/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProof

/-!
# `Release.TwoRun.CycleFetch`: the fetched instruction word in both runs (C6 b1)

`el0FetchByte_pair` / `fetchWord_pair`: from `SLow` states under `LoadTableInv` (translation
tables in `pubMem`) with the translation controls public, the EL0 fetch view (`el0FetchByte?`,
`fetchWord?`) gives the same answer in both runs, provided the fetched physical byte is public
memory (`CodePublicAt`, the code is public: a condition on the label's `pubMem`, not a model
premise). The translation is equal (`cfgAtControlLocal`, `readSetLocal` over the public table
bytes), hence the physical address and leaf update; the byte read after the update agrees on
`pubMem` (`applyUpdate_get?_agree`). Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- The physical byte an EL0 fetch of `va` reads in `s` is public memory. -/
@[expose] def CodePublicAt (pubMem : Nat → Prop) (s : State) (va : BitVec 64) : Prop :=
  ∀ c pa u, cfgAt s va = some c →
    okResult (translate c (memOf s) fetchAccess va) = some (pa, u) → pubMem pa

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

/-- Both runs' EL0 fetch view of one byte agree. -/
theorem el0FetchByte_pair {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop}
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ s₁ s₂)
    (va : BitVec 64) (hcode : CodePublicAt pubMem s₁ va) :
    el0FetchByte? s₁ va = el0FetchByte? s₂ va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hcfg : cfgAt s₂ va = cfgAt s₁ va :=
    IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va (fun l hl => hs.1.regs l (hctl l hl))
  have hcode' := hcode
  simp only [el0FetchByte?, hcfg, Option.bind_eq_bind]
  cases hc : cfgAt s₁ va with
  | none => exact (rfl : (none : Option (BitVec 8)) = none)
  | some c =>
    have htr :
        translate c (memOf s₂) fetchAccess va = translate c (memOf s₁) fetchAccess va :=
      readSetLocal c _ va (memOf s₁) (memOf s₂)
        (fun a ha i hi => memOf_low hs.1 (hs.2.1.tables va c fetchAccess hc a ha i hi))
    simp only [Option.bind]
    rw [htr]
    cases ho : okResult (translate c (memOf s₁) fetchAccess va) with
    | none => exact (rfl : (none : Option (BitVec 8)) = none)
    | some pu =>
      obtain ⟨pa, u⟩ := pu
      cases hm : isMMIO pa
      · simp only [need, hm, Bool.not_false, ↓reduceIte]
        exact applyUpdate_get?_agree hs.1.mem u pa (hcode' c pa u hc ho)
      · simp only [need, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Both runs fetch the same instruction word at `va`. -/
theorem fetchWord_pair {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop}
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ s₁ s₂)
    (va : BitVec 64) (hc0 : CodePublicAt pubMem s₁ va)
    (hc1 : CodePublicAt pubMem s₁ (va + 1)) (hc2 : CodePublicAt pubMem s₁ (va + 2))
    (hc3 : CodePublicAt pubMem s₁ (va + 3)) :
    fetchWord? s₁ va = fetchWord? s₂ va := by
  have h0 := el0FetchByte_pair hctl hs va hc0
  have h1 := el0FetchByte_pair hctl hs (va + 1) hc1
  have h2 := el0FetchByte_pair hctl hs (va + 2) hc2
  have h3 := el0FetchByte_pair hctl hs (va + 3) hc3
  unfold fetchWord?
  rw [h0, h1, h2, h3]

end IsaWitness.Release.TwoRun
