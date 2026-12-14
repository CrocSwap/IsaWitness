/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem loadCount (ld : LoadFacts trace) (imm : Bool)
    (start : TransferStart (loadKey imm) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w false imm).lanes.length :=
  (ld.retired real imm start run user).2.1.rowCount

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

end IsaWitness.Std.SveV1
