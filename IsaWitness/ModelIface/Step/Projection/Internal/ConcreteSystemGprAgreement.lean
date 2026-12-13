/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemGprAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

private def rowIndex (n : Nat) : Fin 31 := ⟨min n 30, by omega⟩

private theorem registerRef_row (n : Nat) :
    register_ref n = Regs.ref_gpr (rowIndex n).val (rowIndex n).isLt := by
  unfold register_ref
  split <;> try rfl
  have le : 30 ≤ n := by
    apply Decidable.byContradiction
    intro hn
    have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n =
        10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20
            ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 :=
      by omega
    rcases small with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 |
        h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 |
            h29 <;> contradiction
  simp only [rowIndex, Nat.min_eq_right le]



theorem gprRead {reads : List Loc} (gs : ∀ i, Loc.gpr i ∈ reads) (n : Nat) :
    ActionRequires reads (read_gpr n) := by
  have source : read_gpr n = (readReg (register_ref n) : SailM (BitVec 64)) := by
    unfold read_gpr register_ref
    split <;> rfl
  rw [source, registerRef_row]
  let i := rowIndex n
  apply RegisterAgreement.wholeRead (.gpr i) (Regs.ref_gpr i.val i.isLt) (gs i)
  intro a b
  simp [Loc.copy, Regs.ref_gpr]

private theorem assertRequires {reads : List Loc} (b : Bool) (msg : String) :
    ActionRequires reads (ArmFull.assert b msg) := by
  cases b
  · exact (actionRequires_closed reads).throw (.Assertion msg)
  · exact (actionRequires_closed reads).pure ()

theorem xRead {reads : List Loc} (gs : ∀ i, Loc.gpr i ∈ reads) (n : Int) (width : Nat) :
    ActionRequires reads (X_read n width) := by
  unfold X_read
  refine (actionRequires_closed reads).bind _ _ (assertRequires _ _) (fun _ =>
    (actionRequires_closed reads).bind _ _ (assertRequires _ _) (fun _ => ?_))
  split
  · refine (actionRequires_closed reads).bind _ _ (gprRead gs _) (fun _ => ?_)
    exact (actionRequires_closed reads).pure _
  · exact (actionRequires_closed reads).pure _

theorem xWrite {reads : List Loc} (n : Int) (width : Nat) (v : BitVec width) :
    ActionRequires reads (X_set n width v) := by
  unfold X_set
  refine (actionRequires_closed reads).bind _ _ (assertRequires _ _) (fun _ =>
    (actionRequires_closed reads).bind _ _ (assertRequires _ _) (fun _ => ?_))
  split
  · unfold ActionRequires
    intro V _
    exact ExceptionVectorAgreement.gprWrite _ _
  · exact (actionRequires_closed reads).pure _

