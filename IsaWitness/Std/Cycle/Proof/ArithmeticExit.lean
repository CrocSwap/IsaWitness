/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Forms.ScalarFP.Witness
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: both decode contexts run the same arithmetic unless BTI traps first.
theorem AccessExit.lawfulCases {F : Type} (E : LawfulStep.LawfulExecSpec F)
    (see : Int) (ks : List Nat) {W : Footprint} {x : State}
    (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (body : ∀ (R : Type) [SailReal R] [SailReal.Laws R] a, AccessExit W x (E.prog R a)) :
    ∀ cs ∈ RealBtiStep.cases E.total see ks, ∀ (R : Type) [SailReal R] [SailReal.Laws R] a,
      AccessExit W x (cs.prog R a) := by
  intro cs hc R _ _ a
  have total : AccessExit W x (E.total.prog R a) := by
    rw [E.total_prog]
    exact body R a
  simp only [RealBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact AccessExit.decodePrefix hd hs see ks total
  · exact AccessExit.decodePrefix hd hs see ks (AccessExit.eodW true total)

private theorem accessFadd : AccessForm Fadd.witness := by
  intro W x hs hd
  exact AccessExit.lawfulCases Fadd.exec Fadd.form.seeIndex [] hd hs (fun R _ _ a => AccessExit.fadd R a)

private theorem accessFsub : AccessForm Fsub.witness := by
  intro W x hs hd
  exact AccessExit.lawfulCases Fsub.exec Fsub.form.seeIndex [] hd hs (fun R _ _ a => AccessExit.fsub R a)

private theorem accessFmul : AccessForm Fmul.witness := by
  intro W x hs hd
  exact AccessExit.lawfulCases Fmul.exec Fmul.form.seeIndex [] hd hs (fun R _ _ a => AccessExit.fmul R a)

private theorem accessFdiv : AccessForm Fdiv.witness := by
  intro W x hs hd
  exact AccessExit.lawfulCases Fdiv.exec Fdiv.form.seeIndex [] hd hs (fun R _ _ a => AccessExit.fdiv R a)

private theorem accessFmadd : AccessForm Fmadd.witness := by
  intro W x hs hd
  exact AccessExit.lawfulCases Fmadd.exec Fmadd.form.seeIndex [] hd hs (fun R _ _ a => AccessExit.fmadd R a)

@[expose] noncomputable def formsFpArithmetic : List Form :=
  [Fadd.form, Fsub.form, Fmul.form, Fdiv.form, Fmadd.form]

theorem checkedFpArithmetic : CheckedAccess formsFpArithmetic := by
  refine CheckedAccess.cons (w := Fadd.witness) rfl accessFadd ?_
  refine CheckedAccess.cons (w := Fsub.witness) rfl accessFsub ?_
  refine CheckedAccess.cons (w := Fmul.witness) rfl accessFmul ?_
  refine CheckedAccess.cons (w := Fdiv.witness) rfl accessFdiv ?_
  refine CheckedAccess.cons (w := Fmadd.witness) rfl accessFmadd ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof

