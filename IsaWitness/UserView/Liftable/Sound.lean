/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.UserView.Interface.Liftable

/-!
# Soundness of the liftability checker (UserView private)

`liftable_sound : LiftableSound`. For valid data, the form's own lists are sound (`FormValid`'s
`reads_ok`, `writes_ok`, `calls_ok`), and `liftable P d = true` puts each list inside the profile's
class, so the program facts transfer by monotonicity of `Prog.Reads`, `Prog.Writes` and
`Prog.Calls` in their location / call-kind lists. Nothing here unfolds a model constant (C9).
-/

@[expose] public section
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false

theorem agree_mono {ls ls' : List Loc} (h : ∀ l ∈ ls, l ∈ ls') {r r' : Regs}
    (ha : Agree ls' r r') : Agree ls r r' :=
  fun l hl => ha l (h l hl)

theorem Prog.Reads.mono {ls ls' : List Loc} (h : ∀ l ∈ ls, l ∈ ls') {p : Prog}
    (hp : p.Reads ls) : p.Reads ls' := by
  induction hp with
  | done => exact .done
  | setRegs hg _ ih =>
    exact .setRegs (fun s s' r r' hs hr => hg s s' r r' (agree_mono h hs) (agree_mono h hr)) ih
  | bump _ ih => exact .bump ih
  | skip hk _ ih => exact .skip (fun r r' hr => hk r r' (agree_mono h hr)) ih
  | peek hf _ ih => exact .peek (fun r r' hr => hf r r' (agree_mono h hr)) ih
  | choose _ ih => exact .choose ih
  | test hc _ _ iht ihe => exact .test (fun s s' hs => hc s s' (agree_mono h hs)) iht ihe
  | call hc _ ih => exact .call (fun s s' hs => hc s s' (agree_mono h hs)) ih
  | raise he => exact .raise (fun s s' hs => he s s' (agree_mono h hs))

theorem Prog.Writes.mono {ws ws' : List Loc} (h : ∀ l ∈ ws, l ∈ ws') {p : Prog}
    (hp : p.Writes ws) : p.Writes ws' := by
  induction hp with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun l hl => h l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem Prog.Calls.mono {cs cs' : List CallKind} (h : ∀ k ∈ cs, k ∈ cs') {p : Prog}
    (hp : p.Calls cs) : p.Calls cs' := by
  induction hp with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hc _ ih => exact .call (fun s => h _ (hc s)) ih
  | raise => exact .raise

/-- The three list inclusions `liftable` decides. -/
theorem liftable_lists {P : LiftProfile} {form : Form} {d : FormData form}
    (h : liftable P d = true) :
    (∀ l ∈ d.reads, l ∈ readClass P d) ∧ (∀ l ∈ d.writes, l ∈ writeClass P) ∧
      (∀ k ∈ d.calls, k ∈ P.calls) := by
  simp only [liftable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem liftable_sound : LiftableSound := by
  intro Q V P form d hv hl
  obtain ⟨hr, hw, hc⟩ := liftable_lists hl
  exact
    { reads := fun c hcase real _ x => (hv.reads_ok c hcase real x).mono hr
      writes := fun c hcase real _ x => (hv.writes_ok c hcase real x).mono hw
      calls := fun c hcase real _ x => (hv.calls_ok c hcase real x).mono hc }

end IsaWitness.Std.UserView
