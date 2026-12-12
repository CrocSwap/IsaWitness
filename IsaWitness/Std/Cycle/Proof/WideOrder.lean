/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Forms.LoadStore.LS64.Ld64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv0
import all IsaWitness.Std.Forms.LoadStore.LS64.Ld64b.Defs
import all IsaWitness.Std.Forms.LoadStore.LS64.St64b.Defs
import all IsaWitness.Std.Forms.LoadStore.LS64.St64bv.Defs
import all IsaWitness.Std.Forms.LoadStore.LS64.St64bv0.Defs
import all IsaWitness.Std.Kit.LoadStore.LS64.Defs
import all IsaWitness.Std.Kit.LoadStore.LS64Store.Defs
import all IsaWitness.Std.Kit.LoadStore.LS64V.Defs
import all IsaWitness.Std.Kit.LoadStore.LS64V0.Defs
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.LoadStore
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem ls64Guard {k : Prog} (h : FaultOrder k) : FaultOrder (ls64Check k) := by
  unfold ls64Check
  refine skip (peek fun p => ?_)
  split
  · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem lsvGuard {k : Prog} (h : FaultOrder k) : FaultOrder (lsvCheck k) := by
  unfold lsvCheck
  refine skip (peek fun p => ?_)
  split
  · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem lsoGuard {k : Prog} (h : FaultOrder k) : FaultOrder (lsoCheck k) := by
  unfold lsoCheck
  refine skip (peek fun p => ?_)
  split
  · split
    · exact fail
    · exact choice fun _ => choice fun _ => choice fun _ =>
      call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done
  · exact h

theorem wideDesc (op : MemOp) (tc : Bool) {k : AccessDescriptor → Prog}
    (h : ∀ a, FaultOrder (k a)) : FaultOrder (accLS64Prog op tc k) :=
  choice fun _ => skip (peek h)

theorem wideReadLoop (d : BitVec 512) (rt : BitVec 5) (i n : Nat) :
    let p := RangeTransfer.programFrom i n (ld64Lower d rt) () (fun _ => speTail)
    FaultOrder p ∧ p.Calls [] ∧ p.Raises [] := by
  induction n generalizing i with
  | zero => exact ⟨spe, speQuiet⟩
  | succ n ih =>
    have h := (ih (i + 1)).2
    exact ⟨closed.bump (skip (peek fun _ => afterWrite h)),
      .bump (.skip (.peek fun _ => .setRegs h.1)), .bump (.skip (.peek fun _ => .setRegs h.2))⟩

theorem wideRead (rn rt : BitVec 5) (tc : Bool) : FaultOrder (ld64Prog rn rt tc) := by
  unfold ld64Prog
  exact ls64Guard (closed.bump (closed.bump (wideDesc _ _ fun _ => base rn fun _ =>
    call (fun _ h => h) (fun _ => trivial) fun d => (wideReadLoop d rt 0 8).1)))

theorem wideStoreLoop (rt : BitVec 5) (i n : Nat) (d : BitVec 512) {k : BitVec 512 → Prog}
    (h : ∀ v, FaultOrder (k v)) :
    FaultOrder (RangeTransfer.programFrom i n (st64Lower rt) d k) := by
  induction n generalizing i d with
  | zero => exact h d
  | succ n ih => exact peek fun _ => closed.bump (skip (peek fun _ => ih (i + 1) _))

theorem wideStore (rn rt : BitVec 5) (tc : Bool) : FaultOrder (st64bProg rn rt tc) := by
  unfold st64bProg st64Prog
  exact ls64Guard (choice fun _ => closed.bump (closed.bump (wideDesc _ _ fun _ =>
    wideStoreLoop _ 0 8 _ fun _ => base rn fun _ =>
      call (fun _ h => h) (fun _ => trivial) fun _ => spe)))

theorem wideStatus (rs : BitVec 5) (st : BitVec 64) : FaultOrder (statusProg rs st) := by
  unfold statusProg
  split
  · exact spe
  · exact afterWrite speQuiet

theorem wideRet (rn rt rs : BitVec 5) (tc : Bool) : FaultOrder (stvProg rn rt rs tc) := by
  unfold stvProg
  exact lsvGuard (choice fun _ => closed.bump (closed.bump (wideDesc _ _ fun _ =>
    wideStoreLoop _ 0 8 _ fun _ => base rn fun _ =>
      call (fun _ h => h) (fun _ => trivial) (wideStatus rs))))

theorem wideAcc (rn rt rs : BitVec 5) (tc : Bool) : FaultOrder (stvoProg rn rt rs tc) := by
  unfold stvoProg
  exact lsoGuard (choice fun _ => closed.bump (choice fun _ => wideDesc _ _ fun _ =>
    peek fun _ => peek fun _ => closed.bump (skip (peek fun _ =>
      wideStoreLoop _ 1 7 _ fun _ => base rn fun _ =>
        call (fun _ h => h) (fun _ => trivial) (wideStatus rs)))))

end FaultOrder

private theorem censusLd64b : CensusFaultForm Ld64b.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Ld64b.D Ld64b.form.seeIndex [] ?_⟩
  intro b x
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.wideRead _ _ _))
    (FaultOrder.eod b FaultOrder.fail)

private theorem censusSt64b : CensusFaultForm St64b.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases St64b.D St64b.form.seeIndex [] ?_⟩
  intro b x
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.wideStore _ _ _))
    (FaultOrder.eod b FaultOrder.fail)

private theorem censusSt64bv : CensusFaultForm St64bv.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases St64bv.D St64bv.form.seeIndex [] ?_⟩
  intro b x
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.wideRet _ _ _ _))
    (FaultOrder.eod b FaultOrder.fail)

private theorem censusSt64bv0 : CensusFaultForm St64bv0.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases St64bv0.D St64bv0.form.seeIndex [] ?_⟩
  intro b x
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.wideAcc _ _ _ _))
    (FaultOrder.eod b FaultOrder.fail)

@[expose] noncomputable def formsWide : List Form :=
  [Ld64b.form,
   St64b.form,
   St64bv.form,
   St64bv0.form]

theorem checkedWide : CheckedCensus formsWide := by
  refine CheckedCensus.cons Ld64b.witness rfl censusLd64b ?_
  refine CheckedCensus.cons St64b.witness rfl censusSt64b ?_
  refine CheckedCensus.cons St64bv.witness rfl censusSt64bv ?_
  refine CheckedCensus.cons St64bv0.witness rfl censusSt64bv0 ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
