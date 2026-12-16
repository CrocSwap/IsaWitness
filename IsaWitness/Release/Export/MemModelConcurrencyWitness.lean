/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelConcurrency
@[expose] public section
/-!
# Non-vacuity witness for the weak N-thread consumer (Lane CO; burn-5 r1 H2, rule 13)

A concrete 2-thread run in Sail log format (one-byte accesses), with one OS step:

| step | agent | Sail access |
|---|---|---|
| 0 | thread 0 | `STR`  1 to `x = 0x100` (plain) |
| 1 | OS (atomic) | writes 7 to `z = 0x200` (a syscall's buffer write) |
| 2 | thread 0 | `STLR` 1 to `flag = 0x300` (release) |
| 3 | thread 1 | `LDAR` `flag`, observes 1 (acquire) |
| 4 | thread 1 | `LDR` `x`, observes 1 |
| 5 | thread 1 | `LDR` `z`, observes 7 (reads the OS write) |

with its candidate execution `ex` (rf: 0→4, 2→3, 1→5; co: initial writes first). For EVERY
variant `v`, `witness` discharges all hypotheses of
`MemModelConcurrency.crossAgentForward_of_atomic_drf`: `RealizesRunMT`, `Cat.Consistent`,
`BlocksAtAtomicMT`, `DataRaceFreeAt v ex RunEv.IsUser` and `StepForward (hb ex)`; and
`witness_crossAgentForward` applies the theorem. Message passing is DRF through the release/acquire
pair (`hb04`: `po; syncEdge; po`).

`not_drf`: global `DataRaceFree` FAILS on this run (the OS write of `z` races thread 1's read),
so the global-DRF consumer cannot apply and the user-event restriction is what makes the weak
consumer apply.

Proof device: `Cat.Consistent` and the boundary premise come from one global order (`rank`,
the step index), via `OrderConsistent.consistent_of_order`; the remaining facts are finite case
checks over the seven event classes (`ev_cases`).
-/

namespace IsaWitness.Release.Export.MemModelConcurrencyWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1
def wrE (pa : Nat) (b : BitVec 8) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) (some b) none
def rdE (pa : Nat) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) false

def cyc (e : Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : HwTrace :=
  { log := [e], mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.cycle (cyc (wrE 0x100 1 .AS_normal) 0),
       .atomic .os [(0x200#64, 7#8)],
       .cycle (cyc (wrE 0x300 1 .AS_rel_or_acq) 0),
       .cycle (cyc (rdE 0x300 .AS_rel_or_acq) 1),
       .cycle (cyc (rdE 0x100 .AS_normal) 1),
       .cycle (cyc (rdE 0x200 .AS_normal) 7)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i < 3 then 0 else 1

theorem len : T.steps.length = 6 := rfl

def sidx : Conformance.RunEv T → Option Nat
  | .init _ => none
  | .step i _ => some i.val

def ev0 : Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev1 : Conformance.RunEv T := .step ⟨1, by decide⟩ (⟨0, by decide⟩ : Fin 1)
def ev2 : Conformance.RunEv T := .step ⟨2, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev3 : Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev4 : Conformance.RunEv T := .step ⟨4, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev5 : Conformance.RunEv T := .step ⟨5, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

theorem ev_cases (e : Conformance.RunEv T) :
    (∃ a, e = .init a) ∨ e = ev0 ∨ e = ev1 ∨ e = ev2 ∨ e = ev3 ∨ e = ev4 ∨ e = ev5 := by
  rcases e with a | ⟨⟨k, hk⟩, e⟩
  · exact .inl ⟨a, rfl⟩
  · right
    match k, hk, e with
    | 0, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inl rfl
    | 0, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 1, _, ⟨0, _⟩ => exact .inr (.inl rfl)
    | 2, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inl rfl))
    | 2, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 3, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inl rfl)))
    | 3, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 4, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | 4, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 5, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inr (.inr rfl))))
    | 5, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h

def rfP : List (Nat × Nat) := [(0, 4), (2, 3), (1, 5)]
def coP : List (Nat × Addr) := [(0, 0x100#64), (1, 0x200#64), (2, 0x300#64)]

def ex : CandidateExec (Conformance.RunEv T) where
  ev := Conformance.runBaseEvMT T thr
  po := Conformance.runPoMT T thr
  rf := fun w r => ∃ i j, sidx w = some i ∧ sidx r = some j ∧ (i, j) ∈ rfP
  co := fun w1 w2 => ∃ a j, w1 = .init a ∧ sidx w2 = some j ∧ (j, a) ∈ coP
  rmw := Conformance.liftCycleRel T (fun tr => tr.base.rmw)
  amo := Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := Conformance.liftCycleRel T (fun tr => tr.base.lxsx)
  sm := Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

macro "evcases " a:ident : tactic =>
  `(tactic| rcases ev_cases $a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl)

/-! ## Event metadata -/

def locOf' : Conformance.RunEv T → Addr
  | .init a => a
  | .step i _ => match i.val with
    | 0 => 0x100#64 | 1 => 0x200#64 | 2 => 0x300#64 | 3 => 0x300#64 | 4 => 0x100#64
    | _ => 0x200#64

theorem loc_ev (e : Conformance.RunEv T) :
    (ex.ev e).loc = some (locOf' e) ∧ (ex.ev e).size = 1 := by
  rcases ev_cases e with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem locRel_iff (v : Variant) (a b : Conformance.RunEv T) :
    ex.locRel v a b ↔ locOf' a = locOf' b := by
  have ha := loc_ev a; have hb := loc_ev b
  unfold CandidateExec.locRel
  split
  · simp only [Event.overlapsLoc, ha.1, hb.1, ha.2, hb.2, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro h; rw [h]; omega
  · simp only [Event.sameExactLoc, ha.1, hb.1, beq_iff_eq]

/-! ## The global order -/

def rank (e : Conformance.RunEv T) : Nat :=
  match sidx e with
  | none => 0
  | some i => i + 1

def ord : Rel (Conformance.RunEv T) := fun a b => rank a < rank b

theorem rank_step (i : Fin T.steps.length) (e : (T.steps[i]).evType) :
    rank (.step i e) = i.val + 1 := rfl

theorem stepPo_false (i : Fin T.steps.length) (e1 e2 : (T.steps[i]).evType) :
    ¬ Conformance.stepPo T.steps[i] e1 e2 := by
  obtain ⟨k, hk⟩ := i
  match k, hk, e1, e2 with
  | 0, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h⟩
    have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 1, _, k1, k2 =>
    intro h; have h1 : k1.val < 1 := k1.isLt; have h2 : k2.val < 1 := k2.isLt
    have : k1.val < k2.val := h; omega
  | 2, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h⟩
    have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 3, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h⟩
    have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 4, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h⟩
    have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 5, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h⟩
    have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega

theorem po_ord (a b : Conformance.RunEv T) (h : ex.po a b) : ord a b := by
  cases a with
  | init _ => cases b <;> exact h.elim
  | step i1 e1 =>
    cases b with
    | init _ => exact h.elim
    | step i2 e2 =>
      simp only [ex, Conformance.runPoMT] at h
      split at h
      · rename_i heq; subst heq; exact absurd h (stepPo_false _ _ _)
      · split at h
        · show rank _ < rank _
          rw [rank_step, rank_step]; omega
        · exact h.elim

theorem lift_same {rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier} (a b : Conformance.RunEv T)
    (h : Conformance.liftCycleRel T rel a b) : rank a = rank b := by
  cases a with
  | init _ => cases b <;> exact h.elim
  | step i1 e1 =>
    cases b with
    | init _ => exact h.elim
    | step i2 e2 =>
      simp only [Conformance.liftCycleRel] at h
      split at h
      · rename_i heq; subst heq; rfl
      · exact h.elim

theorem lift_rmw_false (i : Fin T.steps.length) (e1 e2 : (T.steps[i]).evType) :
    ¬ Conformance.stepCycleRel (fun tr => tr.base.rmw) T.steps[i] e1 e2 := by
  obtain ⟨k, hk⟩ := i
  match k, hk, e1, e2 with
  | 1, _, _, _ => exact id
  | 0, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩) <;>
    · have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 2, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩) <;>
    · have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 3, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩) <;>
    · have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 4, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩) <;>
    · have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega
  | 5, _, ⟨_, _⟩, ⟨_, _⟩ =>
    rintro (⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩, -, -, h, -⟩) <;>
    · have : i < 1 := hi; have : j < 1 := hj; simp [Fin.lt_def] at h; omega

theorem rmw_empty : EmptyRel ex.rmw := by
  intro a b h
  cases a with
  | init _ => cases b <;> exact h.elim
  | step i1 e1 =>
    cases b with
    | init _ => exact h.elim
    | step i2 e2 =>
      simp only [ex, Conformance.liftCycleRel] at h
      split at h
      · rename_i heq; subst heq; exact lift_rmw_false _ _ _ h
      · exact h.elim

theorem lift_iico_false (i : Fin T.steps.length) (e1 e2 : (T.steps[i]).evType) :
    ¬ Conformance.stepCycleRel (fun tr => tr.base.iicoData) T.steps[i] e1 e2 ∧
    ¬ Conformance.stepCycleRel (fun tr => tr.base.iicoCtrl) T.steps[i] e1 e2 ∧
    ¬ Conformance.stepCycleRel (fun tr => tr.base.iicoOrder) T.steps[i] e1 e2 := by
  obtain ⟨k, hk⟩ := i
  match k, hk, e1, e2 with
  | 0, _, ⟨_, _⟩, ⟨_, _⟩ => exact ⟨id, id, id⟩
  | 1, _, _, _ => exact ⟨id, id, id⟩
  | 2, _, ⟨_, _⟩, ⟨_, _⟩ => exact ⟨id, id, id⟩
  | 3, _, ⟨_, _⟩, ⟨_, _⟩ => exact ⟨id, id, id⟩
  | 4, _, ⟨_, _⟩, ⟨_, _⟩ => exact ⟨id, id, id⟩
  | 5, _, ⟨_, _⟩, ⟨_, _⟩ => exact ⟨id, id, id⟩

theorem lift_step {rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier} {a b : Conformance.RunEv T}
    (h : Conformance.liftCycleRel T rel a b) :
    ∃ i e1 e2, a = .step i e1 ∧ b = .step i e2 ∧ Conformance.stepCycleRel rel T.steps[i] e1 e2 := by
  cases a with
  | init _ => cases b <;> exact h.elim
  | step i1 e1 =>
    cases b with
    | init _ => exact h.elim
    | step i2 e2 =>
      simp only [Conformance.liftCycleRel] at h
      split at h
      · rename_i heq; subst heq; exact ⟨i1, e1, e2, rfl, rfl, h⟩
      · exact h.elim

theorem iico_empty : EmptyRel ex.iicoData ∧ EmptyRel ex.iicoCtrl ∧ EmptyRel ex.iicoOrder := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
  · obtain ⟨i, e1, e2, -, -, h⟩ := lift_step h
    have := lift_iico_false i e1 e2
    first | exact this.1 h | exact this.2.1 h | exact this.2.2 h

theorem rfP_lt : ∀ p ∈ rfP, p.1 < p.2 := by decide

theorem rf_ord (w r : Conformance.RunEv T) (h : ex.rf w r) : ord w r := by
  obtain ⟨i, j, hi, hj, hm⟩ := h
  have := rfP_lt _ hm
  simp only [ord, rank, hi, hj]; omega

theorem co_ord (w1 w2 : Conformance.RunEv T) (h : ex.co w1 w2) : ord w1 w2 := by
  obtain ⟨a, j, rfl, hj, -⟩ := h
  show rank _ < rank w2
  unfold rank; rw [hj]; simp [sidx]

theorem fr_empty : EmptyRel ex.fr := by
  rintro r w ⟨w0, ⟨i, j, hi, -, -⟩, ⟨a, k, rfl, -, -⟩⟩
  simp [sidx] at hi

def gord (v : Variant) : OrderConsistent.GlobalOrd v ex where
  no_tag := fun a h => by
    rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bool.false_ne_true h
  ord := ord
  ord_trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
  po_sub_ord := po_ord
  iicoData_sub_ord := fun a b h => (iico_empty.1 a b h).elim
  iicoCtrl_sub_ord := fun a b h => (iico_empty.2.1 a b h).elim
  iicoOrder_sub_ord := fun a b h => (iico_empty.2.2 a b h).elim
  rmw_sub_ord := fun a b h => (rmw_empty a b h).elim
  sm_comp_ord := fun a b c hab hbc => by
    have := lift_same b c hbc
    show rank a < rank c
    rw [← this]; exact hab
  irrefl := fun _ h => Nat.lt_irrefl _ h
  rf_sub := rf_ord
  ca_sub := fun a b h => h.elim (fun h => (fr_empty a b h).elim) (co_ord a b)

theorem consistent (v : Variant) : Cat.Consistent v ex :=
  OrderConsistent.consistent_of_order (gord v) (OrderConsistent.atomicAxiom_of_rmw_empty rmw_empty)

theorem rf_src {w r : Conformance.RunEv T} (h : ex.rf w r) :
    (sidx r = some 3 ∧ w = ev2) ∨ (sidx r = some 4 ∧ w = ev0) ∨ (sidx r = some 5 ∧ w = ev1) := by
  obtain ⟨i, j, hi, hj, hm⟩ := h
  rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hi <;>
    cases hj <;>
    first
    | exact absurd hm (by decide)
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr (.inl ⟨rfl, rfl⟩)
    | exact .inr (.inr ⟨rfl, rfl⟩)

theorem rf_val (w r : Conformance.RunEv T) (h : ex.rf w r) : (ex.ev w).val = (ex.ev r).val := by
  rcases rf_src h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;>
    rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hr <;> rfl

theorem rf_total (r : Conformance.RunEv T) (h : ex.R r) : ∃ w, ex.rf w r := by
  rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Bool.false_ne_true h).elim
    | exact ⟨ev2, 2, 3, rfl, rfl, by decide⟩
    | exact ⟨ev0, 0, 4, rfl, rfl, by decide⟩
    | exact ⟨ev1, 1, 5, rfl, rfl, by decide⟩

theorem co_tid (a b : Conformance.RunEv T) (h : ex.co a b) : (ex.ev b).tid.isSome = true := by
  obtain ⟨_, j, -, hj, -⟩ := h
  rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hj

theorem wellFormed (v : Variant) : ex.WellFormed v where
  rf_type := by
    intro w r h
    rcases rf_src h with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;>
      rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hr <;>
      exact ⟨rfl, rfl, (locRel_iff v _ _).2 rfl⟩
  rf_func := by
    intro w1 w2 r h1 h2
    rcases rf_src h1 with ⟨hr1, rfl⟩ | ⟨hr1, rfl⟩ | ⟨hr1, rfl⟩ <;>
    rcases rf_src h2 with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩ <;>
    first | rfl | (rw [hr1] at hr2; cases hr2)
  co_loc := by
    rintro w1 w2 ⟨a, j, rfl, hj, hm⟩
    rcases ev_cases w2 with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hj <;>
      simp [coP] at hm <;> subst hm <;>
      exact ⟨rfl, rfl, (locRel_iff v _ _).2 rfl⟩
  co_irrefl := by
    rintro a ⟨b, j, rfl, hj, -⟩
    cases hj
  co_trans := by
    rintro a b c ⟨_, _, -, hj, -⟩ ⟨_, _, rfl, -, -⟩
    cases hj
  co_total_same_loc := by
    intro w1 w2 hw1 hw2 hl hne
    rw [locRel_iff] at hl
    rcases ev_cases w1 with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ev_cases w2 with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (Bool.false_ne_true hw1).elim
      | exact (Bool.false_ne_true hw2).elim
      | exact absurd rfl hne
      | exact absurd hl (by decide)
      | (cases hl; exact absurd rfl hne)
      | (refine .inl ⟨_, _, rfl, rfl, ?_⟩; cases hl; decide)
      | (refine .inr ⟨_, _, rfl, rfl, ?_⟩; cases hl; decide)
  rmw_type := fun r w h => (rmw_empty r w h).elim

theorem realizes (v : Variant) : Conformance.RealizesRunMT v T thr ex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rf_val, rf_total, co_tid, wellFormed v⟩

/-! ## Happens-before, boundary premise, data-race freedom -/

theorem trans_ord {r : Rel (Conformance.RunEv T)} (h : Included r ord) :
    Included (rPlus r) ord := by
  intro a b hab
  induction hab with
  | single hs => exact h _ _ hs
  | tail _ hs ih => exact Nat.lt_trans ih (h _ _ hs)

theorem hb_ord : Included (DRFSC.hb ex) ord :=
  trans_ord fun a b h =>
    h.elim (fun h => po_ord a b h.2.2.2.2) (fun h => rf_ord a b h.2.2.2.2.2.2.1)

theorem hcompat : Conformance.StepForward T (DRFSC.hb ex) := by
  intro i j a b h _
  have := hb_ord _ _ h
  simp only [ord, rank_step] at this; omega

theorem blocks (v : Variant) : Conformance.BlocksAtAtomicMT v T ex := by
  intro a h
  have hsub : Included (rUnion (Cat.ob v ex) (Conformance.atomicBoundaryOrderMT T)) ord := by
    intro x y hxy
    rcases hxy with hob | hab
    · exact OrderConsistent.ob_sub (gord v) x y hob
    · cases x with
      | init _ => cases y <;> exact hab.elim
      | step i1 e1 =>
        cases y with
        | init _ => exact hab.elim
        | step i2 e2 => show rank _ < rank _; rw [rank_step, rank_step]; have := hab.1; omega
  exact Nat.lt_irrefl _ (trans_ord hsub a a h)

theorem sameLoc_loc (v : Variant) {a b : Conformance.RunEv T} (h : Cat.sameLoc v ex a b) :
    locOf' a = locOf' b := by
  rcases h with ⟨y, ⟨x, ⟨rfl, -⟩, hl⟩, ⟨rfl, -⟩⟩ | ⟨y, ⟨x, ⟨rfl, ⟨ht, -⟩⟩, -⟩, -⟩
  · exact (locRel_iff v _ _).1 hl
  · exact ((gord v).no_tag _ ht).elim

theorem po02 : ex.po ev0 ev2 := ⟨by decide, rfl⟩
theorem po34 : ex.po ev3 ev4 := ⟨by decide, rfl⟩

theorem sync23 : DRFSC.syncEdge ex ev2 ev3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, ⟨2, 3, rfl, rfl, by decide⟩, fun h => absurd h.2 (by decide)⟩

theorem hb23 : DRFSC.hb ex ev2 ev3 := .single (.inr sync23)

theorem hb04 : DRFSC.hb ex ev0 ev4 :=
  have h02 : DRFSC.hb ex ev0 ev2 := .single (.inl ⟨rfl, rfl, rfl, rfl, po02⟩)
  have h03 : DRFSC.hb ex ev0 ev3 := .tail h02 (.inr sync23)
  .tail h03 (.inl ⟨rfl, rfl, rfl, rfl, po34⟩)

theorem drf_user (v : Variant) : DRFSC.DataRaceFreeAt v ex Conformance.RunEv.IsUser := by
  intro a b hua hub _ _ hc _
  have hl := sameLoc_loc v hc.2.2.2.2.2.1
  have hne := hc.2.2.2.2.1
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hua.elim
    | exact hub.elim
    | exact absurd rfl hne
    | exact absurd hl (by decide)
    | exact .inl hb04
    | exact .inr hb04
    | exact .inl hb23
    | exact .inr hb23

/-! ## The witness, and that it needs the user-event restriction -/

/-- All hypotheses of `crossAgentForward_of_atomic_drf` hold for the witness run, for every
variant. -/
theorem witness (v : Variant) :
    Conformance.RealizesRunMT v T thr ex ∧ Cat.Consistent v ex ∧
      Conformance.BlocksAtAtomicMT v T ex ∧
      DRFSC.DataRaceFreeAt v ex Conformance.RunEv.IsUser ∧
      Conformance.StepForward T (DRFSC.hb ex) :=
  ⟨realizes v, consistent v, blocks v, drf_user v, hcompat⟩

theorem witness_crossAgentForward (v : Variant) : Conformance.CrossAgentForward T thr ex :=
  MemModelConcurrency.crossAgentForward_of_atomic_drf (v := v) ex
    (realizes v) (consistent v) (blocks v) (drf_user v) hcompat

theorem transGen_head {α : Type} {r : Rel α} {a b : α} (h : rPlus r a b) : ∃ c, r a c := by
  induction h with
  | single hs => exact ⟨_, hs⟩
  | tail _ _ ih => exact ih

theorem no_hb_from_ev1 (c : Conformance.RunEv T) : ¬ DRFSC.hb ex ev1 c := by
  intro h
  obtain ⟨d, hd⟩ := transGen_head h
  rcases hd with hpo | hsy
  · have hpo := hpo.2.2.2.2
    rcases ev_cases d with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hpo
      | (have h2 : rank _ < rank _ := po_ord _ _ hpo; exact absurd h2 (by decide))
  · exact Bool.false_ne_true hsy.2.2.1

/-- Global `DataRaceFree` FAILS on the witness: the OS step's write of `z` (step 1) and thread 1's
read of `z` (step 5) conflict and are not hb-ordered. So the global-DRF consumer does not apply
to this run, and the user-event restriction (`DataRaceFreeAt … IsUser`) is what makes the weak
consumer apply (burn-5 r1 H2). -/
theorem not_drf (v : Variant) : ¬ DRFSC.DataRaceFree v ex := by
  intro h
  have hne : ev1 ≠ ev5 := fun h => absurd (congrArg sidx h) (by decide)
  have hc : DRFSC.Conflicting v ex ev1 ev5 :=
    ⟨rfl, rfl, rfl, rfl, hne,
      .inl ⟨ev5, ⟨ev1, ⟨rfl, ⟨.inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩,
        (locRel_iff v _ _).2 rfl⟩, ⟨rfl, ⟨.inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩⟩,
      .inl rfl⟩
  rcases h ev1 ev5 trivial trivial rfl rfl hc (fun h => absurd h.2 (by decide)) with h | h
  · exact no_hb_from_ev1 _ h
  · have h2 : rank _ < rank _ := hb_ord _ _ h; exact absurd h2 (by decide)

end IsaWitness.Release.Export.MemModelConcurrencyWitness
