/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.S3ProjQuietRun

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `ErrorCallsDefs` — `ErrorCalls` algebra over `ExecInvP` (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

/-- Generic call obligation over `ExecInvP W r`, call predicate `Q`, and terminal classifier. -/
def ErrorCalls (Q : ∀ {α : Type}, State → Call α → Prop) (E : State → Prop)
    (W : Footprint) (ks : List CallKind) (r : State)
    (term : ∀ {α : Type}, Call α → Prop) : Prop :=
  ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → Q u a →
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u))

theorem ErrorCalls.nil {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop} :
    ErrorCalls @Q E W [] r @term := by
  intro _ _ _ h
  cases h

theorem ErrorCalls.cons {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {k : CallKind} {ks : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop}
    (h1 : ErrorCalls @Q E W [k] r @term)
    (h2 : ErrorCalls @Q E W ks r @term) :
    ErrorCalls @Q E W (k :: ks) r @term := by
  intro α a u hm hi hq
  rcases List.mem_cons.1 hm with rfl | hrest
  · exact h1 a u (List.mem_cons_self ..) hi hq
  · exact h2 a u hrest hi hq

theorem ErrorCalls.append {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {ks1 ks2 : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop}
    (h1 : ErrorCalls @Q E W ks1 r @term)
    (h2 : ErrorCalls @Q E W ks2 r @term) :
    ErrorCalls @Q E W (ks1 ++ ks2) r @term := by
  intro α a u hm hi hq
  rcases List.mem_append.1 hm with h | h
  · exact h1 a u h hi hq
  · exact h2 a u h hi hq

theorem ErrorCalls.subset {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {ks1 ks2 : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop}
    (hsub : ∀ k ∈ ks1, k ∈ ks2) (h : ErrorCalls @Q E W ks2 r @term) :
    ErrorCalls @Q E W ks1 r @term := by
  intro α a u hm hi hq
  exact h a u (hsub _ hm) hi hq

theorem ErrorCalls.nonterm_of_errorCalls {Q : ∀ {α : Type}, State → Call α → Prop}
    {E : State → Prop} {W : Footprint} {ks : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop}
    (h : ErrorCalls @Q E W ks r @term) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → Q u a → ¬ term a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u) :=
  fun a u hm hi hq hnt => (h a u hm hi hq).1 hnt

theorem ErrorCalls.term_of_errorCalls {Q : ∀ {α : Type}, State → Call α → Prop}
    {E : State → Prop} {W : Footprint} {ks : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop}
    (h : ErrorCalls @Q E W ks r @term) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → Q u a → term a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) E ((a.run : SailM α) u) :=
  fun a u hm hi hq ht => (h a u hm hi hq).2 ht

end IsaWitness.Cycle.Proof.L6.L5B
