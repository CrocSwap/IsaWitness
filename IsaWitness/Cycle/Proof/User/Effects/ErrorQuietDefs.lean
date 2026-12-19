/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

/-- Beyond a write to the visible state or a terminal call, require that the
suffix returns. In particular, an undefined raise is still an entry path. -/
def Prog.Returns (p : Prog) : Prop := ∀ s, ∃ t, p.run s = .ok () t

/-- Structural error-quietness predicate over a register footprint `R` and terminal calls `Term`. -/
def Prog.ErrorQuiet (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp k =>
      ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧
        Prog.ErrorQuiet R Term k) ∨ Prog.Returns k
  | .bump _ k => Prog.ErrorQuiet R Term k
  | .skip _ k => Prog.ErrorQuiet R Term k
  | .peek _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .test _ t e => Prog.ErrorQuiet R Term t ∧ Prog.ErrorQuiet R Term e
  | .call c k =>
      ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ErrorQuiet R Term (k v)) ∨
      ((∀ s, Term (c s)) ∧ ∀ v, Prog.Returns (k v))
  | .raise _ => True

end IsaWitness.Cycle.Proof.User.Effects
