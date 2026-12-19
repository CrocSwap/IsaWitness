/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.ProfileCondition
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Cycle.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Proof.User.Faults.ErrorQuietWrites

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `ProfileOrderDefs` — `ProfileOrder` combinators (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem profileOrder_of_errorOrder {p : Prog} (h : ErrorOrder p) (safe : p.DrawsSafe) :
    ProfileOrder p :=
  Effects.ErrorOrder.quiet h safe

theorem profileOrder_of_writes {p : Prog} {ws : List Loc} {cs : List CallKind}
    (hdis : ∀ r ∈ Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs,
      ∀ l ∈ ws, LocAlg.overlap r l = false)
    (hnt : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ¬ PartTakenTerm c)
    (hw : p.Writes ws) (hc : p.Calls cs) :
    ProfileOrder p :=
  errorQuiet_of_writes hdis hnt hw hc

theorem profileOrder_done : ProfileOrder .done := trivial

theorem profileOrder_raise (e : State → exception) : ProfileOrder (.raise e) := trivial

theorem profileOrder_bump (n : Nat) {k : Prog} (h : ProfileOrder k) : ProfileOrder (.bump n k) := h

theorem profileOrder_skip (f : Regs → List Nat) {k : Prog} (h : ProfileOrder k) :
    ProfileOrder (.skip f k) := h

theorem profileOrder_peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (.peek f k) := h

theorem profileOrder_test {f : State → Bool} {t e : Prog}
    (ht : ProfileOrder t) (he : ProfileOrder e) : ProfileOrder (.test f t e) := ⟨ht, he⟩

theorem profileOrder_choose {α : Type} (n : Nat) (u : Undef α) {k : α → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (.choose n u k) := h

theorem profileOrder_setRegs_of_returns {g : State → Regs → Regs} {fp : Footprint} {k : Prog}
    (h : Effects.Prog.Returns k) : ProfileOrder (.setRegs g fp k) :=
  Or.inr h

theorem profileOrder_call_term {α : Type} {f : State → Call α} {k : α → Prog}
    (ht : ∀ s, PartTakenTerm (f s)) (hk : ∀ a, Effects.Prog.Returns (k a)) :
    ProfileOrder (.call f k) :=
  Or.inr ⟨ht, hk⟩

end IsaWitness.Cycle.Proof.User.Faults
