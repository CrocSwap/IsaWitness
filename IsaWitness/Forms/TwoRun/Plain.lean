/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BtiStep

/-!
# `Forms.TwoRun.Plain`: two-run rule for straight-line programs (D1634)

A plain program has no control flow on state, no calls and no value draws: register updates,
draw-site bumps and a state-independent `raise`. Its events are empty, so two runs from
low-equivalent states always agree on the observation, whatever secret operands the updates read.
The output label is the input label without the program's write set `plainWrites` (one rule for
every integer data-processing execute of this shape).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- Straight-line programs. -/
inductive Plain : Prog → Prop where
  | done : Plain .done
  | setRegs {g fp k} : Plain k → Plain (.setRegs g fp k)
  | bump {site k} : Plain k → Plain (.bump site k)
  | raise {e : State → exception} : (∀ s s' : State, e s = e s') → Plain (.raise e)

/-- The write set of a program along its unique path (the `setRegs` footprints). -/
@[expose] def plainWrites : Prog → List Loc
  | .setRegs _ fp k => fp ++ plainWrites k
  | .bump _ k => plainWrites k
  | _ => []

theorem plain_writes : ∀ {p : Prog}, Plain p → p.Writes (plainWrites p)
  | _, .done => .done
  | _, .setRegs (fp := fp) h =>
      .setRegs (fun l hl => List.mem_append_left _ hl)
        (Prog.Writes.mono (plain_writes h) (fun l hl => List.mem_append_right fp hl))
  | _, .bump h => .bump (plain_writes h)
  | _, .raise _ => .raise
where
  /-- `Prog.Writes` is monotone in the write set. -/
  Prog.Writes.mono {ws ws' : List Loc} {p : Prog} (h : p.Writes ws) (hs : ∀ l ∈ ws, l ∈ ws') :
      p.Writes ws' := by
    induction h with
    | done => exact .done
    | setRegs hf _ ih => exact .setRegs (fun l hl => hs l (hf l hl)) ih
    | bump _ ih => exact .bump ih
    | skip _ ih => exact .skip ih
    | peek _ ih => exact .peek ih
    | choose _ ih => exact .choose ih
    | test _ _ iht ihe => exact .test iht ihe
    | call _ ih => exact .call ih
    | raise => exact .raise

theorem lab_le_drop (L : Lab) (ws : List Loc) : L.Le (L.drop ws) := fun _ _ h =>
  ⟨fun l hl => h.regs l (mem_drop hl).1, h.choice, h.occ, h.mem, h.inv, h.inv'⟩

variable [A : Facts] {er : Event → Event}

/-- The plain rule with a fixed write set `W` covering every update. -/
theorem pair_plainW {L : Lab} {W : List Loc}
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r)) :
    ∀ {p : Prog}, Plain p → p.FramesOK → p.Writes W →
      ProgPair er (L.drop W) (L.drop W) (L.drop W) p p := by
  intro p hp
  induction hp with
  | done => intro _ _; exact pair_done (Lab.Le.refl _)
  | setRegs _ ih =>
    intro hf hw
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    exact pair_setRegs
      (low_setRegs fr fr (drop_self hsub) (fun _ h => h)
        (fun s h => hinv _ _ (fr s) hsub _ h) (fun s h => hinv _ _ (fr s) hsub _ h))
      (ih hk hk')
  | bump _ ih =>
    intro hf hw
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    exact pair_bump (ih hk hk')
  | raise he => intro _ _; exact pair_raise (fun s s' _ => he s s') (Lab.Le.refl _)

/-- The plain rule: from `L` to `L` without the program's write set. -/
theorem pair_plain {L : Lab} {p : Prog} (hp : Plain p) (hf : p.FramesOK)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g →
      (∀ w ∈ fp, w ∈ plainWrites p) → ∀ r, L.inv r → L.inv (g r)) :
    ProgPair er L (L.drop (plainWrites p)) (L.drop (plainWrites p)) p p :=
  ProgPair.mono (lab_le_drop L _) (Lab.Le.refl _) (Lab.Le.refl _)
    (pair_plainW hinv hp hf (plain_writes hp))

end IsaWitness.Forms.TwoRun
