/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Cycle.Proof.SveV1.M.Fold
public import IsaWitness.Chip.Interface.SveV1.MTransfer

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open Cycle UserView Exception.SvcDecode
set_option autoImplicit false

variable {trace : VATrace} {s t : State} {w : BitVec 32} {real : Type} [SailReal real]
  {k : DeltaKey} {p : BytePlan} {store : Bool} {ids : List Nat}

/-- Use the exact suffix projected by Leak.eventDelta in the Step consumer. -/
theorem suffixOfAppend {δ} (eq : t.events.toList = s.events.toList ++ δ) :
    (t.events.extract s.events.size t.events.size).toList = δ := by
  rw [Array.toList_extract, eq]
  have sz : t.events.size = (s.events.toList ++ δ).length := by
    rw [← Array.length_toList, eq]
  rw [sz, ← Array.length_toList, List.extract_eq_take_drop, List.drop_left,
    List.length_append, Nat.add_sub_cancel_left, List.take_length]

theorem Observed.rowCount (o : Observed trace s t p store ids) :
    (trace (t.events.extract s.events.size t.events.size).toList).length = ids.length := by
  obtain ⟨δ, eq, rows⟩ := o
  rw [suffixOfAppend eq, rows, BytePlan.rows, List.length_map]

theorem TransferFault.count (o : TransferFault trace s t p store) (vl : p.vlBits = 128) :
    (trace (t.events.extract s.events.size t.events.size).toList).length < 16 ∧
      (1 < p.stride →
        (trace (t.events.extract s.events.size t.events.size).toList).length < 8) := by
  obtain ⟨δ, eq, bound⟩ := o.strict vl
  rw [suffixOfAppend eq]
  exact bound

theorem fullTraceRetires (cy : CycleTraceFacts trace) (ld : LoadTraceFacts trace)
    (st : StoreTraceFacts trace) (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let n := (trace (t.events.extract s.events.size t.events.size).toList).length
    (t.regs.PSTATE.EL ≠ EL0 → n < 16) ∧
    (n = 16 → t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t) := by
  have strict : t.regs.PSTATE.EL ≠ EL0 →
      (trace (t.events.extract s.events.size t.events.size).toList).length < 16 := by
    intro fault
    have vl : ∀ wr imm, (planOf s w wr imm).vlBits = 128 :=
      fun _ _ => congrArg Int.toNat (matchedLength start.matched)
    have reg (h : RegisterKey k) := cy.register real h start run
    cases k
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · exact ((ld.failed real false start run fault).count (vl _ _)).1
    · exact ((ld.failed real true start run fault).count (vl _ _)).1
    · exact ((st.failed real false start run fault).count (vl _ _)).1
    · exact ((st.failed real true start run fault).count (vl _ _)).1
  refine ⟨strict, fun full => ?_⟩
  have user := Classical.byContradiction fun h => (Nat.ne_of_lt (strict h)) full
  exact ⟨user, cy.retire real start run user⟩

/-- Whole-bank preservation also implies the GB10 low-128 guarantee. The converse
is not required for either count or row shape. -/
theorem LoadFacts.toV2 (ld : LoadFacts trace) : LoadFactsV2 trace where
  retired := ld.retired
  failed := by
    intro real inst imm s t w start run above j
    rw [ld.failed real imm start run above]
    exact ⟨rfl, .inl rfl⟩

theorem loadCountV2 (ld : LoadFactsV2 trace) (imm : Bool)
    (start : TransferStart (loadKey imm) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w false imm).lanes.length :=
  (ld.retired real imm start run user).2.1.rowCount

theorem loadCount (ld : LoadFacts trace) (imm : Bool)
    (start : TransferStart (loadKey imm) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w false imm).lanes.length :=
  loadCountV2 ld.toV2 imm start run user

theorem storeCount (st : StoreFacts trace) (imm : Bool)
    (start : TransferStart (storeKey imm) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w true imm).lanes.length :=
  (st.retired real imm start run user).2.1.rowCount

theorem wideStoreCount (st : StoreFacts trace) (imm : Bool)
    (start : TransferStart (storeKey imm) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (wide : 1 < (planOf s w true imm).stride) :
    (trace (t.events.extract s.events.size t.events.size).toList).length ≤ 8 := by
  have bound := ((planOf s w true imm).laneBound
    (congrArg Int.toNat (matchedLength start.matched))).2 wide
  by_cases user : t.regs.PSTATE.EL = EL0
  · rw [storeCount st imm start run user]
    exact bound
  · obtain ⟨n, hn, obs⟩ := st.prefixTaken real imm start run user
    rw [obs.rowCount, List.length_take, Nat.min_eq_left hn]
    exact Nat.le_trans hn bound


private theorem transferRows (start : TransferStart k s w) (vl : p.vlBits =
    (SimdLength.lengthAt s.regs).toNat)
    (obs : Observed trace s t p store p.lanes ∨ TransferFault trace s t p store) :
    ∃ js, (∃ tail, p.lanes = js ++ tail) ∧ js.length ≤ 16 ∧
      trace (t.events.extract s.events.size t.events.size).toList = p.rows store js := by
  have h := (p.laneBound (vl.trans (congrArg Int.toNat (matchedLength start.matched)))).1
  rcases obs with ⟨δ, eq, rows⟩ | ⟨δ, eq, rows⟩ | ⟨js, i, tail, lanes, δ, eq, rows⟩
  · exact ⟨p.lanes, ⟨[], (List.append_nil _).symm⟩, h, by rw [suffixOfAppend eq, rows]⟩
  · exact ⟨[], ⟨p.lanes, rfl⟩, Nat.zero_le _, by rw [suffixOfAppend eq, rows]⟩
  · rw [lanes, List.length_append] at h
    exact ⟨js, ⟨i :: tail, lanes⟩, by omega, by rw [suffixOfAppend eq, rows]⟩

private theorem byteRowsOfObservation (start : TransferStart k s w) (vl : p.vlBits =
    (SimdLength.lengthAt s.regs).toNat)
    (obs : Observed trace s t p store p.lanes ∨ TransferFault trace s t p store)
    (dir : if store then k = .st1bBr ∨ k = .st1bBi else k = .ld1bBr ∨ k = .ld1bBi) :
    let tr := trace (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBr ∨ k = .st1bBi else k = .ld1bBr ∨ k = .ld1bBi) := by
  obtain ⟨js, _, le, eq⟩ := transferRows start vl obs
  dsimp only
  rw [eq, BytePlan.rows, List.length_map]
  refine ⟨le, fun row mem => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨_, _, rfl, dir⟩

theorem byteRowsV2 (cy : CycleTraceFacts trace) (ld : LoadFactsV2 trace)
    (lf : LoadTraceFacts trace) (st : StoreFacts trace) (sf : StoreTraceFacts trace)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := trace (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBr ∨ k = .st1bBi else k = .ld1bBr ∨ k = .ld1bBi) := by
  have load (imm : Bool) (h : TransferStart (loadKey imm) s w) :
      Observed trace s t (planOf s w false imm) false (planOf s w false imm).lanes ∨
        TransferFault trace s t (planOf s w false imm) false := by
    by_cases user : t.regs.PSTATE.EL = EL0
    · exact .inl (ld.retired real imm h run user).2.1
    · exact .inr (lf.failed real imm h run user)
  have write (imm : Bool) (h : TransferStart (storeKey imm) s w) :
      Observed trace s t (planOf s w true imm) true (planOf s w true imm).lanes ∨
        TransferFault trace s t (planOf s w true imm) true := by
    by_cases user : t.regs.PSTATE.EL = EL0
    · exact .inl (st.retired real imm h run user).2.1
    · exact .inr (sf.failed real imm h run user)
  by_cases reg : RegisterKey k
  · obtain ⟨_, eq, quiet⟩ := cy.register real reg start run
    dsimp only
    rw [suffixOfAppend eq, quiet]
    simp
  cases k
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · exact byteRowsOfObservation start rfl (load false start) (Or.inl rfl)
  · exact byteRowsOfObservation start rfl (load true start) (Or.inr rfl)
  · exact byteRowsOfObservation start rfl (write false start) (Or.inl rfl)
  · exact byteRowsOfObservation start rfl (write true start) (Or.inr rfl)

theorem byteRows (cy : CycleTraceFacts trace) (ld : LoadFacts trace)
    (lf : LoadTraceFacts trace) (st : StoreFacts trace) (sf : StoreTraceFacts trace)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := trace (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBr ∨ k = .st1bBi else k = .ld1bBr ∨ k = .ld1bBi) := by
  exact byteRowsV2 cy ld.toV2 lf st sf start run

/-- A nonempty trace rules out both the preemption and the register-only keys. -/
theorem dataObserved (cy : CycleTraceFacts trace) {inv : Inventory} (cycle : CycleFacts inv)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (data : trace (t.events.extract s.events.size t.events.size).toList ≠ []) :
    cycleA64Word s = some w ∧ (k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi) ∧
      ∃ drawn f x, ReachExec s f x drawn w ∧ WordResult (inv k) w x ∧
        RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t := by
  have active (q : Quiet trace s t) : False := by
    obtain ⟨_, eq, quiet⟩ := q
    exact data (by rw [suffixOfAppend eq, quiet])
  obtain ⟨_, _, fetch⟩ := start.fetch
  obtain ⟨u, ok, _, path⟩ :=
    cycle real fetch start.matched start.aligned start.view k start.hit
  rw [run] at ok
  cases ok
  rcases path with ⟨pre, _⟩ | ⟨seen, drawn, f, x, reach, _, word, outcome⟩
  · exact (active (cy.preempt real start run pre)).elim
  refine ⟨seen, ?_, drawn, f, x, reach, word, outcome⟩
  have mem (reg : RegisterKey k) := active (cy.register real reg start run)
  cases k <;> simp [RegisterKey] at mem ⊢

end IsaWitness.Std.SveV1
