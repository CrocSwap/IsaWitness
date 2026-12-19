/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
/-!
# `FormAvoids` from per-form facts (M1a P5-3, Doug D1746)

`FormAvoids inv ls w` quantifies over every form `w` may decode to (directly or on the SEE
retry), but only over forms in `inv`. S3's hypotheses need `inv` only inside the canonical table
(`S3HypFullG.invCanon`), so a card may run with the sub-inventory of its own forms
(`restrictInv canon fs`). Then `FormAvoids` holds for every word as soon as each listed form's
effects avoid `ls` (`FormOK`), which is a per-form check (P6's table). A form's calls are framed
by any write list that covers a proved footprint of the call (`callFrames_mono`).
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- A form's effects avoid `ls`: its writes do not overlap `ls`, and its calls are framed by its
writes. -/
def FormOK {f : Form} (W : FormWitness f) (ls : List Loc) : Prop :=
  (∀ x ∈ W.effects.writes, ∀ l ∈ ls, x.overlaps l = false) ∧
    ∀ k ∈ W.effects.calls, CallFrames k W.effects.writes

/-- `FormAvoids` for every word, when every form of the inventory avoids `ls`. -/
theorem formAvoids_of_inv {inv : InventoryWitnesses} {ls : List Loc}
    (h : ∀ (f : Form) (W : FormWitness f), inv f = some W → FormOK W ls) (w : BitVec 32) :
    FormAvoids inv ls w :=
  fun d _ => h d.form d.witness d.inInv

/-- The sub-inventory of `canon` on the forms selected by `p`. -/
noncomputable def restrictInv (canon : InventoryWitnesses) (p : Form → Prop) [DecidablePred p] :
    InventoryWitnesses :=
  fun f => if p f then canon f else none

theorem restrictInv_sub {canon : InventoryWitnesses} {p : Form → Prop} [DecidablePred p]
    {f : Form} {W : FormWitness f} (h : restrictInv canon p f = some W) : canon f = some W := by
  unfold restrictInv at h
  split at h
  · exact h
  · cases h

/-- **Non-vacuity of `FormAvoids`** for a card's sub-inventory: if every selected form of `canon`
avoids `ls`, every word avoids `ls` over `restrictInv canon p`. -/
theorem formAvoids_restrict {canon : InventoryWitnesses} {ls : List Loc} {p : Form → Prop}
    [DecidablePred p] (h : ∀ (f : Form), p f → ∀ W : FormWitness f, canon f = some W → FormOK W ls)
    (w : BitVec 32) : FormAvoids (restrictInv canon p) ls w := by
  refine formAvoids_of_inv (fun f W hW => ?_) w
  unfold restrictInv at hW
  split at hW
  · exact h f ‹_› W hW
  · cases hW

/-- A call framed by `ws` is framed by any write list covering `ws` (location by location). -/
theorem callFrames_mono {k : CallKind} {ws ws' : List Loc} (h : CallFrames k ws)
    (hsub : ∀ x ∈ ws, ∀ l : Loc, (∀ y ∈ ws', y.overlaps l = false) → x.overlaps l = false) :
    CallFrames k ws' :=
  fun c hk s l hl => h c hk s l (fun x hx => hsub x hx l hl)

/-- The covering condition of `callFrames_mono` when `ws ⊆ ws'`. -/
theorem cover_of_subset {ws ws' : List Loc} (hsub : ∀ x ∈ ws, x ∈ ws') :
    ∀ x ∈ ws, ∀ l : Loc, (∀ y ∈ ws', y.overlaps l = false) → x.overlaps l = false :=
  fun x hx _ hl => hl x (hsub x hx)

end IsaWitness.Std.Cycle.InstrFrame
