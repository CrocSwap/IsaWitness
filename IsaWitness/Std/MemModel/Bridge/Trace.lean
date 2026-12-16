/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecSinglePE
public section
/-!
# B3: the observed-trace execution of a hardware run (O-B3a/O-B3b, reviewer-2 A1)

A hardware run is recorded as an `HwTrace`: the thread's event sequence in Sail's log format, the
initial memory, and the byte value the hardware returned for each read byte (`obs`). The log is
the HARDWARE's (its write values and later addresses depend on what earlier reads observed), not
a Sail-generated one; relating it to a Sail run re-runs the program with the observations fed
back (`ReadLogged`'s `ReadsAgree`; reviewer-2 LOW-1). Its candidate executions
(`HwTrace.exec x srcf`) have the byte events of the log, `po` = log order, `co` = initial write
then log order per byte, read values `obs`, and `rf` given by a source choice `srcf`: each read
byte reads from `srcf i`. The source is existential (`RealizesTrace`): a realizing execution picks
some source per read byte that is a write to the same byte holding the observed value
(`ValidSrc`). Nothing here assumes that `obs` are the replay values: that is B3c's conclusion,
from `Cat.Consistent` (reviewer-2 HIGH-B3h).

* `traceExec_wellFormed`: a valid source choice gives a well-formed execution (O-B3a content).
* `traceExec_singlePE`: and a `SinglePE.SinglePEExec` with `ord := po` (O-B3b content).
* `HwTrace.toHwRun`, `realizesTrace_realizes`: the C2 run record and `Conformance.Realizes` of a
  realizing execution; `realizesTrace_singlePE`: such an execution is a single-PE execution.
Chip-agnostic (D1629).
-/

open Sail

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

variable {bs : List BAcc} (m0 : Addr → BitVec 8) (obs : Fin bs.length → BitVec 8)

/-- The `Exec` event of a byte event, with observed read values. -/
@[expose] def evOfT (e : BEv bs) : Event :=
  match e with
  | .inl i =>
    { kind := if bs[i].isWrite then .write else .read, isAcquire := bs[i].acq,
      isAcquirePC := bs[i].acqPC, isRelease := bs[i].rel, isExclusive := bs[i].excl,
      isAtomic := bs[i].atomic, tid := some 0, loc := some bs[i].addr, size := 1,
      val := (if bs[i].isWrite then bs[i].val else obs i).zeroExtend 64, instId := bs[i].inst }
  | .inr a =>
    { kind := .write, isInit := true, tid := none, loc := some a, size := 1,
      val := (m0 a).zeroExtend 64 }

variable (bs) in
/-- The observed-trace execution with read sources `srcf`. -/
@[expose] def traceExec (srcf : Fin bs.length → BEv bs) : CandidateExec (BEv bs) :=
  { toExec bs m0 with
    ev := evOfT m0 obs
    rf := fun w r => ∃ i : Fin bs.length, r = .inl i ∧ bs[i].isWrite = false ∧ w = srcf i }

/-- A valid source choice: each read byte reads from a write to its byte that holds the observed
value. -/
structure ValidSrc (srcf : Fin bs.length → BEv bs) : Prop where
  wr : ∀ i : Fin bs.length, bs[i].isWrite = false → isWr (srcf i) = true
  loc : ∀ i : Fin bs.length, bs[i].isWrite = false → locOf (srcf i) = bs[i].addr
  val : ∀ i : Fin bs.length, bs[i].isWrite = false → wVal m0 (srcf i) = obs i

variable (srcf : Fin bs.length → BEv bs)

theorem W_iffT (e : BEv bs) : (traceExec bs m0 obs srcf).W e ↔ isWr e = true := by
  cases e <;>
    simp [traceExec, evOfT, isWr, CandidateExec.W, CandidateExec.setOf, Event.isW] <;>
    split <;> simp_all

theorem R_iffT (e : BEv bs) : (traceExec bs m0 obs srcf).R e ↔ isWr e = false := by
  cases e <;>
    simp [traceExec, evOfT, isWr, CandidateExec.R, CandidateExec.setOf, Event.isR] <;>
    split <;> simp_all

theorem locRel_iffT (v : Variant) (a b : BEv bs) :
    (traceExec bs m0 obs srcf).locRel v a b ↔ locOf a = locOf b := by
  rw [← locRel_iff v m0 a b]
  cases a <;> cases b <;> exact Iff.rfl

variable {m0 obs srcf}

/-- **O-B3a content**: a valid source choice gives a well-formed execution. -/
theorem traceExec_wellFormed (v : Variant) (h : ValidSrc m0 obs srcf) :
    (traceExec bs m0 obs srcf).WellFormed v where
  rf_type := by
    rintro w r ⟨i, rfl, hr, rfl⟩
    exact ⟨(W_iffT m0 obs srcf _).2 (h.wr i hr), (R_iffT m0 obs srcf _).2 hr,
      (locRel_iffT m0 obs srcf v _ _).2 (h.loc i hr)⟩
  rf_func := by
    rintro w₁ w₂ r ⟨i, rfl, _, rfl⟩ ⟨i', hi, _, rfl⟩
    cases hi; rfl
  co_loc := by
    rintro a b ⟨ha, hb, hl, _⟩
    exact ⟨(W_iffT m0 obs srcf _).2 ha, (W_iffT m0 obs srcf _).2 hb,
      (locRel_iffT m0 obs srcf v _ _).2 hl⟩
  co_irrefl := (toExec_wellFormed (bs := bs) v m0).co_irrefl
  co_trans := (toExec_wellFormed (bs := bs) v m0).co_trans
  co_total_same_loc := by
    intro a b h1 h2 hl hne
    exact (toExec_wellFormed (bs := bs) v m0).co_total_same_loc a b
      ((W_iff m0 _).2 ((W_iffT m0 obs srcf _).1 h1))
      ((W_iff m0 _).2 ((W_iffT m0 obs srcf _).1 h2))
      ((locRel_iff v m0 _ _).2 ((locRel_iffT m0 obs srcf v _ _).1 hl)) hne
  rmw_type := by
    intro r w hrw
    obtain ⟨hr, hw, hpo, hl⟩ := (toExec_wellFormed (bs := bs) v m0).rmw_type r w hrw
    exact ⟨(R_iffT m0 obs srcf _).2 ((R_iff m0 _).1 hr),
      (W_iffT m0 obs srcf _).2 ((W_iff m0 _).1 hw),
      hpo, (locRel_iffT m0 obs srcf v _ _).2 ((locRel_iff v m0 _ _).1 hl)⟩

theorem isPE_iffT (e : BEv bs) :
    SinglePE.isPE (traceExec bs m0 obs srcf) e ↔ ∃ i, e = .inl i := by
  cases e <;> simp [SinglePE.isPE, traceExec, evOfT]

theorem isInit_iffT (e : BEv bs) :
    SinglePE.isInit (traceExec bs m0 obs srcf) e ↔ ∃ a, e = .inr a := by
  cases e <;> simp [SinglePE.isInit, traceExec, evOfT]

theorem evOfT_val (e : BEv bs) (he : isWr e = true) :
    (evOfT m0 obs e).val = (wVal m0 e).zeroExtend 64 := by
  cases e with
  | inl i => simp only [isWr] at he; simp only [evOfT, wVal]; split <;> simp_all
  | inr a => rfl

/-- **O-B3b content**: a valid source choice gives a single-PE execution, `ord := po`. -/
def traceExec_singlePE (v : Variant) (h : ValidSrc m0 obs srcf) :
    SinglePE.SinglePEExec v (traceExec bs m0 obs srcf) :=
  have T := toExec_singlePE (bs := bs) v m0
  { one_thread := by
      intro a b ha hb
      obtain ⟨i, rfl⟩ := (isPE_iffT a).1 ha; obtain ⟨j, rfl⟩ := (isPE_iffT b).1 hb; rfl
    po_pe := by
      rintro a b ⟨i, j, rfl, rfl, _⟩
      exact ⟨(isPE_iffT _).2 ⟨i, rfl⟩, (isPE_iffT _).2 ⟨j, rfl⟩⟩
    po_irrefl := T.po_irrefl
    po_trans := T.po_trans
    po_total_m := by
      intro a b ha hb _ _ _ _ hne
      obtain ⟨i, rfl⟩ := (isPE_iffT a).1 ha; obtain ⟨j, rfl⟩ := (isPE_iffT b).1 hb
      rcases Nat.lt_or_gt_of_ne (fun e => hne (congrArg Sum.inl (Fin.ext e))) with e | e
      · exact Or.inl ⟨i, j, rfl, rfl, e⟩
      · exact Or.inr ⟨j, i, rfl, rfl, e⟩
    rf_total := by
      intro r hr
      have hr := (R_iffT m0 obs srcf r).1 hr
      cases r with
      | inl i => exact ⟨srcf i, i, rfl, hr, rfl⟩
      | inr a => simp [isWr] at hr
    rf_val := by
      rintro w r ⟨i, rfl, hr, rfl⟩
      show (evOfT m0 obs _).val = (evOfT m0 obs _).val
      rw [evOfT_val _ (h.wr i hr), h.val i hr]
      simp only [evOfT]; split <;> simp_all
    init_co_min := by
      rintro a (j | b) ⟨_, _, _, hc⟩
      · exact (isPE_iffT _).2 ⟨j, rfl⟩
      · cases a <;> exact absurd hc id
    init_co_lt_pe := by
      intro iw w hiw hw hiwW hwW hl
      obtain ⟨a, rfl⟩ := (isInit_iffT iw).1 hiw; obtain ⟨j, rfl⟩ := (isPE_iffT w).1 hw
      exact ⟨(W_iffT m0 obs srcf _).1 hiwW, (W_iffT m0 obs srcf _).1 hwW,
        (locRel_iffT m0 obs srcf v _ _).1 hl, trivial⟩
    read_pe := by
      intro r hr
      have hr := (R_iffT m0 obs srcf r).1 hr
      cases r with
      | inl i => exact (isPE_iffT _).2 ⟨i, rfl⟩
      | inr a => simp [isWr] at hr
    init_is_w := by
      intro a ha
      obtain ⟨x, rfl⟩ := (isInit_iffT a).1 ha; exact (W_iffT m0 obs srcf _).2 rfl
    no_tag := by
      intro a; cases a <;> simp [traceExec, evOfT, CandidateExec.Tag, CandidateExec.setOf]
    all_exp_m := by
      intro a _; cases a <;> simp [traceExec, evOfT, CandidateExec.Exp, CandidateExec.setOf]
    sm_pe := by
      rintro a b ⟨i, rfl, rfl⟩; exact Iff.rfl
    ord := (traceExec bs m0 obs srcf).po
    ord_irrefl := T.po_irrefl
    ord_trans := T.po_trans
    ord_pe := by
      rintro a b ⟨i, j, rfl, rfl, _⟩
      exact ⟨(isPE_iffT _).2 ⟨i, rfl⟩, (isPE_iffT _).2 ⟨j, rfl⟩⟩
    po_sub_ord := fun _ _ h => h
    iicoData_sub_ord := fun _ _ h => h.elim
    iicoCtrl_sub_ord := fun _ _ h => h.elim
    iicoOrder_sub_ord := fun _ _ h => h.elim
    rmw_sub_ord := by
      rintro a b (⟨i, j, rfl, rfl, hij, _⟩ | ⟨i, j, rfl, rfl, hij, _⟩) <;>
        exact ⟨i, j, rfl, rfl, hij⟩
    sm_comp_ord := by
      rintro a b c hab ⟨i, rfl, rfl⟩; exact hab }

/-- Non-vacuity: with the replay values as observations, the replay sources are valid. -/
theorem validSrc_replay : ValidSrc m0 (fun i => evVal m0 (.inl i)) (src bs) where
  wr i _ := (src_isWr i).1
  loc i _ := (src_isWr i).2
  val i hr := by
    show wVal m0 (src bs i) = evVal m0 (.inl i)
    simp only [evVal, hr, Bool.false_eq_true, ite_false]

end IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel

/-- A hardware run of one thread: its Sail event log, initial memory, the byte the hardware
returned for each read byte, and the deployment's single-threaded predicate. -/
structure HwTrace where
  log : List Sail.ConcurrencyInterfaceV1.Event
  mem : Std.ExtHashMap Nat (BitVec 8)
  obs : Fin (Thread.bytesOfLog Thread.armCls log mem 0 0).length → BitVec 8
  singleThreaded : Prop

namespace HwTrace

/-- The byte accesses of a hardware run. -/
abbrev bs (x : HwTrace) : List Thread.BAcc := Thread.bytesOfLog Thread.armCls x.log x.mem 0 0

/-- The candidate execution of a hardware run with read sources `srcf`. -/
abbrev exec (x : HwTrace) (srcf : Fin x.bs.length → Thread.BEv x.bs) :
    CandidateExec (Thread.BEv x.bs) :=
  Thread.traceExec x.bs (Thread.memFn x.mem) x.obs srcf

/-- The C2 run record of a hardware run with read sources `srcf`. -/
@[expose] def toHwRun (x : HwTrace) (srcf : Fin x.bs.length → Thread.BEv x.bs) :
    Conformance.HwRun :=
  ⟨Thread.BEv x.bs, x.exec srcf, x.singleThreaded⟩

end HwTrace

/-- `ex` realizes the hardware run `x`: it is `x`'s execution for some valid source choice. -/
@[expose] def RealizesTrace (x : HwTrace) (ex : CandidateExec (Thread.BEv x.bs)) : Prop :=
  ∃ srcf, Thread.ValidSrc (Thread.memFn x.mem) x.obs srcf ∧ ex = x.exec srcf

/-- O-B3a over the observed trace: a realizing execution is C2's `Conformance.Realizes` of the
run record. -/
theorem realizesTrace_realizes (v : Variant) (x : HwTrace)
    (srcf : Fin x.bs.length → Thread.BEv x.bs)
    (h : Thread.ValidSrc (Thread.memFn x.mem) x.obs srcf) :
    Conformance.Realizes v (x.toHwRun srcf) (x.toHwRun srcf).exec :=
  ⟨rfl, Thread.traceExec_wellFormed v h⟩

/-- O-B3b over the observed trace: a realizing execution is a single-PE execution. -/
theorem realizesTrace_singlePE (v : Variant) (x : HwTrace) (ex : CandidateExec (Thread.BEv x.bs))
    (h : RealizesTrace x ex) : Nonempty (SinglePE.SinglePEExec v ex) := by
  obtain ⟨srcf, hv, rfl⟩ := h
  exact ⟨Thread.traceExec_singlePE v hv⟩

end IsaWitness.Std.MemModel.Bridge
