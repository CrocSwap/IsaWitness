/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.BI
public import IsaWitness.Cycle.Proof.SveV1.M.Rows

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open Cycle UserView Exception.SvcDecode
set_option autoImplicit false

variable {trace : VATrace} {s t : State} {w : BitVec 32} {real : Type} [SailReal real]
  {k : DeltaKey} {p : BytePlan} {store : Bool} {ids : List Nat}

theorem fullTraceRetiresBI (cy : CycleTraceFacts trace) (ld : LoadTraceFactsBI trace)
    (st : StoreTraceFactsBI trace)
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (start : TransferStart k s w)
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
    rcases live with rfl | rfl | rfl | rfl
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · obtain ⟨δ, eq, q⟩ := reg trivial
      rw [suffixOfAppend eq, q]; decide
    · exact ((ld.failed real start run fault).count (vl _ _)).1
    · exact ((st.failed real start run fault).count (vl _ _)).1
  refine ⟨strict, fun full => ?_⟩
  have user := Classical.byContradiction fun h => (Nat.ne_of_lt (strict h)) full
  exact ⟨user, cy.retire real start run user⟩

theorem loadCountBI (ld : LoadFactsBI trace)
    (start : TransferStart (loadKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w false true).lanes.length :=
  (ld.retired real start run user).2.1.rowCount

theorem storeCountBI (st : StoreFactsBI trace)
    (start : TransferStart (storeKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (trace (t.events.extract s.events.size t.events.size).toList).length =
      (planOf s w true true).lanes.length :=
  (st.retired real start run user).2.1.rowCount

theorem byteRowsBI (cy : CycleTraceFacts trace) (ld : LoadFactsBI trace)
    (lf : LoadTraceFactsBI trace) (st : StoreFactsBI trace) (sf : StoreTraceFactsBI trace)
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := trace (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBi else k = .ld1bBi) := by
  by_cases reg : RegisterKey k
  · obtain ⟨_, eq, quiet⟩ := cy.register real reg start run
    dsimp only
    rw [suffixOfAppend eq, quiet]
    simp
  have rows (store : Bool) (direction : if store then k = .st1bBi else k = .ld1bBi)
      (obs : let p := planOf s w store true
             Observed trace s t p store p.lanes ∨ TransferFault trace s t p store) :
      let tr := trace (t.events.extract s.events.size t.events.size).toList
      tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
        (if wr then k = .st1bBi else k = .ld1bBi) := by
    obtain ⟨ids, _, bound, eq⟩ := transferRows start rfl obs
    dsimp only
    rw [eq, BytePlan.rows, List.length_map]
    refine ⟨bound, fun row mem => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, _, rfl, direction⟩
  rcases live with rfl | rfl | rfl | rfl
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · apply rows false rfl
    by_cases user : t.regs.PSTATE.EL = EL0
    · exact .inl (ld.retired real start run user).2.1
    · exact .inr (lf.failed real start run user)
  · apply rows true rfl
    by_cases user : t.regs.PSTATE.EL = EL0
    · exact .inl (st.retired real start run user).2.1
    · exact .inr (sf.failed real start run user)

end IsaWitness.Std.SveV1
