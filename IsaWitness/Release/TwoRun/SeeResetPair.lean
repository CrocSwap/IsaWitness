/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePubOK
public import IsaWitness.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Step.Export.TwoRunFetch

/-!
# `Release.TwoRun.SeeResetPair`: SEE-reset two-run pairing (CT0 O3 `hsee`)

Discharges the per-index SEE-reset obligation of `ct0V_chain` / `ct0V_chain_CR`:
`∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s')`.

`seeReset s` sets only `Register.SEE := -1` (an identical constant in both runs), so:
- `agree_seeReset` preserves `Agree pub` for **any** `pub : List Loc` (and `see_mem_cyclePubE`,
  `see_mem_drop_xFp` witness `Loc.bInt .SEE ∈ pub` across `xFp` drops).
- `walkRegsEq_seeReset` preserves `WalkRegsEq`.
- `slow_seeReset` / `hsee_of_seeReset` / `hsee_of_seeReset_same` / `hseeR_of_seeReset` lift this
  to `SLow` (and `SLow ∧ WalkRegsEq` for `CT0VR`).

Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
set_option autoImplicit false

private theorem loc_copy_set_intBank (k₀ : Bank_Int) (l : Loc) (v : Int) (r₁ r₂ : Regs)
    (h : l.copy r₁ r₂ = r₂) :
    l.copy { r₁ with bank_Int := r₁.bank_Int.set k₀ v }
      { r₂ with bank_Int := r₂.bank_Int.set k₀ v } =
      { r₂ with bank_Int := r₂.bank_Int.set k₀ v } := by
  cases l with
  | bInt k =>
    have hk := congrArg (fun r : Regs => r.bank_Int k) h
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at hk
    simp only [Loc.copy]
    congr 1
    funext k'
    simp only [RegMap.set]
    by_cases h1 : k' = k
    · subst h1
      by_cases h2 : k' = k₀
      · subst h2; simp
      · simp [h2, hk]
    · simp [h1]
  | field f =>
    have hc := congrArg (fun r : Regs => { r with bank_Int := r.bank_Int.set k₀ v }) h
    cases f <;> simpa [Loc.copy] using hc
  | _ =>
    have hc := congrArg (fun r : Regs => { r with bank_Int := r.bank_Int.set k₀ v }) h
    simpa [Loc.copy] using hc

/-- `seeReset` sets `SEE := -1` identically in both runs, preserving `Agree pub` for **any**
`pub : List Loc`. -/
theorem agree_seeReset {pub : List Loc} {r₁ r₂ : Regs} (h : Agree pub r₁ r₂) :
    Agree pub (Register.SEE.set (-1) r₁) (Register.SEE.set (-1) r₂) :=
  fun l hl => loc_copy_set_intBank .SEE l (-1) r₁ r₂ (h l hl)

/-- `seeReset` sets `SEE` to `-1`. -/
theorem seeReset_see (s : State) : Register.SEE.get (seeReset s).regs = -1 := by
  simp [seeReset, Register.SEE, Regs.ref_Int, RegMap.set]

/-- `Loc.bInt .SEE` is in `cyclePubE`. -/
theorem see_mem_cyclePubE : Loc.bInt .SEE ∈ cyclePubE :=
  cyclePub_sub_E _ (by decide)

/-- `Loc.bInt .SEE` survives dropping any written GPR footprint `xFp d`. -/
theorem see_mem_drop_xFp {pub : List Loc} (d : BitVec 5) (h : Loc.bInt .SEE ∈ pub) :
    Loc.bInt .SEE ∈ pub.filter (fun l => (LdstKit.xFp d).all (fun w => !w.overlaps l)) :=
  mem_drop_xFp d (by decide) h

/-- `seeReset` preserves `WalkRegsEq`. -/
theorem walkRegsEq_seeReset {r₁ r₂ : Regs} (h : WalkRegsEq r₁ r₂) :
    WalkRegsEq (Register.SEE.set (-1) r₁) (Register.SEE.set (-1) r₂) := by
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
    ?_, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  by_cases hne : reg = .SEE
  · subst hne; simp [Register.SEE, Regs.ref_Int, RegMap.set]
  · simpa only [Register.SEE, Regs.ref_Int, RegMap.set, hne, ite_false] using h.bInt reg hreg

/-- `Low` preservation across `seeReset`. -/
theorem low_seeReset {L L₀ : Lab}
    (hpub : ∀ l ∈ L₀.pub, l ∈ L.pub)
    (hmem : ∀ a, L₀.pubMem a → L.pubMem a)
    (hinv : ∀ r, L.inv r → L₀.inv (Register.SEE.set (-1) r))
    {s s' : State} (hs : Low L s s') : Low L₀ (seeReset s) (seeReset s') :=
  ⟨fun l hl => agree_seeReset hs.regs l (hpub l hl),
   hs.choice, hs.occ, fun a ha => hs.mem a (hmem a ha),
   hinv s.regs hs.inv, hinv s'.regs hs.inv'⟩

/-- `SLow` preservation across `seeReset`. -/
theorem slow_seeReset {S S₀ : SLab}
    (hpub : ∀ l ∈ S₀.lab.pub, l ∈ S.lab.pub)
    (hmem : ∀ a, S₀.lab.pubMem a → S.lab.pubMem a)
    (hinv : ∀ r, S.lab.inv r → S₀.lab.inv (Register.SEE.set (-1) r))
    (hsinv : ∀ s, S.sinv s → S₀.sinv (seeReset s))
    {s s' : State} (hs : SLow S s s') : SLow S₀ (seeReset s) (seeReset s') :=
  ⟨low_seeReset hpub hmem hinv hs.1, hsinv s hs.2.1, hsinv s' hs.2.2⟩

/-- Same-label `SLow` preservation across `seeReset`. -/
theorem slow_seeReset_same {S : SLab}
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (Register.SEE.set (-1) r))
    (hsinv : ∀ s, S.sinv s → S.sinv (seeReset s))
    {s s' : State} (hs : SLow S s s') : SLow S (seeReset s) (seeReset s') :=
  slow_seeReset (fun _ h => h) (fun _ h => h) hinv hsinv hs

/-- CT0 O3 (`hsee`): per-index SEE-reset pairing for `ct0V_chain` / `ct0V_chain_CR`. -/
theorem hsee_of_seeReset {L L₀ : Nat → SLab} {N : Nat}
    (hpub : ∀ i, i < N → ∀ l ∈ (L₀ i).lab.pub, l ∈ (L i).lab.pub)
    (hmem : ∀ i, i < N → ∀ a, (L₀ i).lab.pubMem a → (L i).lab.pubMem a)
    (hinv : ∀ i, i < N → ∀ r, (L i).lab.inv r → (L₀ i).lab.inv (Register.SEE.set (-1) r))
    (hsinv : ∀ i, i < N → ∀ s, (L i).sinv s → (L₀ i).sinv (seeReset s)) :
    ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s') :=
  fun i hi _ _ hs => slow_seeReset (hpub i hi) (hmem i hi) (hinv i hi) (hsinv i hi) hs

/-- Same-label specialization of `hsee_of_seeReset` (when `L₀ = L`). -/
theorem hsee_of_seeReset_same {L : Nat → SLab} {N : Nat}
    (hinv : ∀ i, i < N → ∀ r, (L i).lab.inv r → (L i).lab.inv (Register.SEE.set (-1) r))
    (hsinv : ∀ i, i < N → ∀ s, (L i).sinv s → (L i).sinv (seeReset s)) :
    ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L i) (seeReset s) (seeReset s') :=
  fun i hi _ _ hs => slow_seeReset_same (hinv i hi) (hsinv i hi) hs

/-- Option-B / `CT0VR` twin: preserves both `SLow` and `WalkRegsEq` across `seeReset`. -/
theorem hseeR_of_seeReset {L L₀ : Nat → SLab} {N : Nat}
    (hpub : ∀ i, i < N → ∀ l ∈ (L₀ i).lab.pub, l ∈ (L i).lab.pub)
    (hmem : ∀ i, i < N → ∀ a, (L₀ i).lab.pubMem a → (L i).lab.pubMem a)
    (hinv : ∀ i, i < N → ∀ r, (L i).lab.inv r → (L₀ i).lab.inv (Register.SEE.set (-1) r))
    (hsinv : ∀ i, i < N → ∀ s, (L i).sinv s → (L₀ i).sinv (seeReset s)) :
    ∀ i, i < N → ∀ s s', SLow (L i) s s' → WalkRegsEq s.regs s'.regs →
      SLow (L₀ i) (seeReset s) (seeReset s') ∧
      WalkRegsEq (seeReset s).regs (seeReset s').regs :=
  fun i hi _ _ hs hw =>
    ⟨slow_seeReset (hpub i hi) (hmem i hi) (hinv i hi) (hsinv i hi) hs, walkRegsEq_seeReset hw⟩

end IsaWitness.Release.TwoRun
