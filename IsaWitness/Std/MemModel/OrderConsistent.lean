/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.SinglePE
public section
/-!
# Consistency from a global order (Lane CO, witness support)

`consistent_of_order`: a candidate execution (any number of threads) is `Cat.Consistent` if it
has an irreflexive transitive order `ord` that contains `po`, the intra-instruction
dependencies, `rmw` (the `SinglePE.LocalOrd` fields, closed under `sm` on the right), `rf` and
`ca` (`fr ∪ co`), and the execution satisfies the `atomic` axiom. This is the sequentially
consistent direction for multi-PE executions: every `aarch64.cat` axiom holds when all
communication goes forward in one order. It is used to discharge `Cat.Consistent` for concrete
non-vacuity witnesses.
-/

namespace IsaWitness.Std.MemModel.OrderConsistent
set_option autoImplicit false

variable {E : Type} {v : Variant} {ex : CandidateExec E}

/-- A global order for consistency: a `LocalOrd` whose order is irreflexive and contains `rf`
and `ca`. -/
structure GlobalOrd (v : Variant) (ex : CandidateExec E) extends SinglePE.LocalOrd v ex where
  irrefl : Irreflexive ord
  rf_sub : Included ex.rf ord
  ca_sub : Included ex.ca ord

private theorem sca_r (h : GlobalOrd v ex) {a b c : E} (hab : h.ord a b)
    (hbc : rOpt ex.scaClass b c) : h.ord a c := by
  rcases hbc with ⟨x, ⟨y, ⟨hy, _⟩, hsm⟩, ⟨hx, _⟩⟩ | rfl
  · subst y; subst x; exact h.sm_comp_ord a b c hab hsm
  · exact hab

private theorem expHazOb_sub (h : GlobalOrd v ex) : Included (Cat.expHazOb v ex) h.ord := by
  intro a b hab
  rcases hab with ⟨b1, ⟨b2, ⟨b3, ⟨b4, ⟨b5, ⟨b6, ⟨b7, ⟨b8, ⟨hab8, _⟩, ⟨hpo, _⟩⟩, ⟨h87, _⟩⟩,
    hsca1⟩, ⟨h65, _⟩⟩, ⟨hca, _⟩⟩, ⟨h43, _⟩⟩, hsca2⟩, ⟨h21, _⟩⟩
  subst hab8; subst h87; subst h65; subst h43; subst h21
  have h1 := sca_r h (h.po_sub_ord _ _ hpo) hsca1
  exact sca_r h (h.ord_trans _ _ _ h1 (h.ca_sub _ _ hca)) hsca2

private theorem obs_sub (h : GlobalOrd v ex) : Included (Cat.obs ex) h.ord := by
  intro a b hab
  rcases hab with ⟨m, hexp, hsca⟩ | ⟨m, htag, _⟩
  · refine sca_r h ?_ hsca
    rcases hexp with ⟨x, ⟨y, ⟨hay, _⟩, ⟨hrf, _⟩⟩, ⟨hxm, _⟩⟩ |
                     ⟨x, ⟨y, ⟨hay, _⟩, ⟨hca, _⟩⟩, ⟨hxm, _⟩⟩
    · subst hay; subst hxm; exact h.rf_sub _ _ hrf
    · subst hay; subst hxm; exact h.ca_sub _ _ hca
  · exfalso
    rcases htag with ⟨x, ⟨y, ⟨hay, _⟩, _⟩, ⟨hxm, ⟨⟨_, ht⟩, _⟩⟩⟩ |
                     ⟨x, ⟨y, ⟨hay, ⟨⟨_, ht⟩, _⟩⟩, _⟩, _⟩
    · exact h.no_tag _ ht
    · exact h.no_tag _ ht

/-- `Cat.ob ⊆ ord`. -/
theorem ob_sub (h : GlobalOrd v ex) : Included (Cat.ob v ex) h.ord := by
  intro a b hab
  induction hab with
  | single hs => exact step hs
  | tail _ hs ih => exact h.ord_trans _ _ _ ih (step hs)
where
  step {a b : E} (hs : rUnion (Cat.hwReqs v ex) (Cat.obs ex) a b) : h.ord a b := by
    rcases hs with (hl | hz) | ho
    · exact SinglePE.localHwReqs_sub_ord v ex h.toLocalOrd a b hl
    · exact expHazOb_sub h a b hz
    · exact obs_sub h a b ho

/-- **Consistency from a global order.** -/
theorem consistent_of_order (h : GlobalOrd v ex) (hat : Cat.atomicAxiom ex) :
    Cat.Consistent v ex where
  external := fun a ha => h.irrefl a (ob_sub h a a ha)
  coRW := by
    intro r ⟨w, hpoRW, hrf⟩
    have hrw : h.ord r w := by
      rcases hpoRW with (⟨y, ⟨x, ⟨hx, _⟩, ⟨hpo, _⟩⟩, ⟨hy, _⟩⟩ |
                         ⟨y, ⟨x, ⟨hx, _⟩, hrmw⟩, ⟨hy, _⟩⟩) |
                         ⟨_, ⟨x, ⟨hx, ⟨⟨_, htag⟩, _⟩⟩, _⟩, _⟩
      · subst hx; subst hy; exact h.po_sub_ord _ _ hpo
      · subst hx; subst hy; exact h.rmw_sub_ord _ _ hrmw
      · subst hx; exact False.elim (h.no_tag _ htag)
    exact h.irrefl r (h.ord_trans _ _ _ hrw (h.rf_sub _ _ hrf))
  coWM := by
    intro w ⟨y, hpoWM, hca⟩
    have hwy : h.ord w y := by
      rcases hpoWM with (⟨y', ⟨w', ⟨hw', _⟩, ⟨hpo, _⟩⟩, ⟨hy', _⟩⟩ |
                         ⟨_, ⟨w', ⟨hw', ⟨⟨_, htag⟩, _⟩⟩, _⟩, _⟩) |
                         ⟨y', ⟨w', ⟨hw', _⟩, ⟨hpo, _⟩⟩, ⟨hy', _⟩⟩
      · subst hw'; subst hy'; exact h.po_sub_ord _ _ hpo
      · subst hw'; exact False.elim (h.no_tag _ htag)
      · subst hw'; subst hy'; exact h.po_sub_ord _ _ hpo
    exact h.irrefl w (h.ord_trans _ _ _ hwy (h.ca_sub _ _ hca))
  atomic := hat

/-- The `atomic` axiom holds when `rmw` is empty. -/
theorem atomicAxiom_of_rmw_empty (h : EmptyRel ex.rmw) : Cat.atomicAxiom ex :=
  fun r w hv => h r w hv.1.1

end IsaWitness.Std.MemModel.OrderConsistent
