/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public import IsaWitness.Std.MemModel.Interface.Thread
public section
/-!
# B3: the candidate execution of a Sail run is a single-PE execution (O-B3b)

`toExec_singlePE`: for every byte-access list `bs` and initial memory `m0`, `toExec bs m0` is a
`SinglePE.SinglePEExec`, with execution order `ord := po` (log order). Byte events are the PE's
events (`tid = some 0`), initial writes are not (`tid = none`); `rf` takes each read's value from
its source (`rf_val`); `co` puts the initial write first (`init_co_lt_pe`); `sm` is the identity
and `rmw ⊆ po`. Chip-agnostic (D1629).
-/

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

variable {bs : List BAcc} (v : Variant) (m0 : Addr → BitVec 8)

theorem isPE_iff (e : BEv bs) : SinglePE.isPE (toExec bs m0) e ↔ ∃ i, e = .inl i := by
  cases e <;> simp [SinglePE.isPE, toExec, evOf]

theorem isInit_iff (e : BEv bs) : SinglePE.isInit (toExec bs m0) e ↔ ∃ a, e = .inr a := by
  cases e <;> simp [SinglePE.isInit, toExec, evOf]

theorem M_iff (e : BEv bs) : (toExec bs m0).M e := by
  cases e <;> simp [toExec, evOf, CandidateExec.M, CandidateExec.setOf, Event.isM, Event.isR,
    Event.isW] <;> split <;> simp

theorem wVal_src (i : Fin bs.length) : evVal m0 (src bs i) = wVal m0 (src bs i) := by
  unfold src; split
  · rename_i j hj
    have hw := (lastW_spec bs hj).2.1
    simp only [evVal, wVal, hw, if_true]
  · rfl

theorem evOf_val (e : BEv bs) : (evOf m0 e).val = (evVal m0 e).zeroExtend 64 := by
  cases e <;> rfl

/-- **O-B3b content**: the candidate execution of byte accesses is a single-PE execution. -/
def toExec_singlePE : SinglePE.SinglePEExec v (toExec bs m0) where
  one_thread := by
    intro a b ha hb
    obtain ⟨i, rfl⟩ := (isPE_iff m0 a).1 ha; obtain ⟨j, rfl⟩ := (isPE_iff m0 b).1 hb; rfl
  po_pe := by
    rintro a b ⟨i, j, rfl, rfl, _⟩
    exact ⟨(isPE_iff m0 _).2 ⟨i, rfl⟩, (isPE_iff m0 _).2 ⟨j, rfl⟩⟩
  po_irrefl := by
    rintro a ⟨i, j, rfl, h, hij⟩; cases h; exact Nat.lt_irrefl _ hij
  po_trans := by
    rintro a b c ⟨i, j, rfl, rfl, hij⟩ ⟨j', k, h, rfl, hjk⟩
    cases h; exact ⟨i, k, rfl, rfl, Nat.lt_trans hij hjk⟩
  po_total_m := by
    intro a b ha hb _ _ _ _ hne
    obtain ⟨i, rfl⟩ := (isPE_iff m0 a).1 ha; obtain ⟨j, rfl⟩ := (isPE_iff m0 b).1 hb
    rcases Nat.lt_or_gt_of_ne (fun h => hne (congrArg Sum.inl (Fin.ext h))) with h | h
    · exact Or.inl ⟨i, j, rfl, rfl, h⟩
    · exact Or.inr ⟨j, i, rfl, rfl, h⟩
  rf_total := by
    intro r hr
    have hr := (R_iff m0 r).1 hr
    cases r with
    | inl i => exact ⟨src bs i, i, rfl, hr, rfl⟩
    | inr a => simp [isWr] at hr
  rf_val := by
    rintro w r ⟨i, rfl, hr, rfl⟩
    show (evOf m0 _).val = (evOf m0 _).val
    rw [evOf_val, evOf_val, wVal_src]
    have : evVal m0 (.inl i : BEv bs) = wVal m0 (src bs i) := by
      simp only [evVal, hr, Bool.false_eq_true, if_false]
    rw [this]
  init_co_min := by
    rintro a (j | b) ⟨_, _, _, h⟩
    · exact (isPE_iff m0 _).2 ⟨j, rfl⟩
    · cases a <;> exact absurd h id
  init_co_lt_pe := by
    intro iw w hiw hw hiwW hwW hl
    obtain ⟨a, rfl⟩ := (isInit_iff m0 iw).1 hiw; obtain ⟨j, rfl⟩ := (isPE_iff m0 w).1 hw
    exact ⟨(W_iff m0 _).1 hiwW, (W_iff m0 _).1 hwW, (locRel_iff v m0 _ _).1 hl, trivial⟩
  read_pe := by
    intro r hr
    have hr := (R_iff m0 r).1 hr
    cases r with
    | inl i => exact (isPE_iff m0 _).2 ⟨i, rfl⟩
    | inr a => simp [isWr] at hr
  init_is_w := by
    intro a ha
    obtain ⟨x, rfl⟩ := (isInit_iff m0 a).1 ha; exact (W_iff m0 _).2 rfl
  no_tag := by
    intro a; cases a <;> simp [toExec, evOf, CandidateExec.Tag, CandidateExec.setOf]
  all_exp_m := by
    intro a _; cases a <;> simp [toExec, evOf, CandidateExec.Exp, CandidateExec.setOf]
  sm_pe := by
    rintro a b ⟨i, rfl, rfl⟩; exact Iff.rfl
  ord := (toExec bs m0).po
  ord_irrefl := by
    rintro a ⟨i, j, rfl, h, hij⟩; cases h; exact Nat.lt_irrefl _ hij
  ord_trans := by
    rintro a b c ⟨i, j, rfl, rfl, hij⟩ ⟨j', k, h, rfl, hjk⟩
    cases h; exact ⟨i, k, rfl, rfl, Nat.lt_trans hij hjk⟩
  ord_pe := by
    rintro a b ⟨i, j, rfl, rfl, _⟩
    exact ⟨(isPE_iff m0 _).2 ⟨i, rfl⟩, (isPE_iff m0 _).2 ⟨j, rfl⟩⟩
  po_sub_ord := fun _ _ h => h
  iicoData_sub_ord := fun _ _ h => h.elim
  iicoCtrl_sub_ord := fun _ _ h => h.elim
  iicoOrder_sub_ord := fun _ _ h => h.elim
  rmw_sub_ord := by
    rintro a b (⟨i, j, rfl, rfl, hij, _⟩ | ⟨i, j, rfl, rfl, hij, _⟩) <;>
      exact ⟨i, j, rfl, rfl, hij⟩
  sm_comp_ord := by
    rintro a b c h ⟨i, rfl, rfl⟩; exact h

end IsaWitness.Std.MemModel.Bridge.Thread
