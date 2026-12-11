/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ViewTS
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
public meta import IsaWitness.Std.Kit.LiftableCheck

/-!
# S3 (c): terminal structure of a program (`ViewQuietTS []`)

`vts_cases` proves `(c.prog real x).ViewQuietTS [] PartTakenTerm` for every case of a form by stepping the program:
a call is either terminal for every state (`call_terminal`, continuation `.done`, which is `Late`) or for none
(`call_nonterminal`). With `R = []` the register-update side is vacuous. `vts_combine` then joins this with the
view census.
-/

open Lean Meta Elab Tactic
open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof.S3ViewTS
set_option maxHeartbeats 400000

public theorem late_done : Prog.done.Late := ⟨.done, .done⟩

public theorem vts_nil_setRegs {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} {k : Prog}
    (h : k.ViewQuietTS [] PartTakenTerm) : (Prog.setRegs g fp fr k).ViewQuietTS [] PartTakenTerm := by
  exact Prog.ViewQuietTS.setRegs_iff.2 (.inl ⟨(fun _ hr => nomatch hr), h⟩)

public theorem vts_call_term {α : Type} {c : State → Call α} {k : α → Prog} (hT : ∀ s, PartTakenTerm (c s))
    (hk : ∀ v, k v = .done) : (Prog.call c k).ViewQuietTS [] PartTakenTerm :=
  Prog.ViewQuietTS.call_terminal hT (fun v => by rw [hk v]; exact late_done)

public theorem vts_call_non {α : Type} {c : State → Call α} {k : α → Prog} (hN : ∀ s, ¬ PartTakenTerm (c s))
    (hk : ∀ v, (k v).ViewQuietTS [] PartTakenTerm) : (Prog.call c k).ViewQuietTS [] PartTakenTerm :=
  Prog.ViewQuietTS.call_nonterminal hN hk

public theorem vts_test {cnd : State → Bool} {t e : Prog} (ht : t.ViewQuietTS [] PartTakenTerm)
    (he : e.ViewQuietTS [] PartTakenTerm) : (Prog.test cnd t e).ViewQuietTS [] PartTakenTerm :=
  Prog.ViewQuietTS.test_iff.2 ⟨ht, he⟩

public theorem vts_peek {α : Type} {f : Regs → α} {k : α → Prog} (hk : ∀ v, (k v).ViewQuietTS [] PartTakenTerm) :
    (Prog.peek f k).ViewQuietTS [] PartTakenTerm := Prog.ViewQuietTS.peek_iff.2 hk

public theorem vts_choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (hk : ∀ v, (k v).ViewQuietTS [] PartTakenTerm) : (Prog.choose site u k).ViewQuietTS [] PartTakenTerm :=
  Prog.ViewQuietTS.choose_iff.2 hk

private meta def isVTS (t : Expr) : Bool := t.getAppFn.isConstOf ``Prog.ViewQuietTS

/-- Put the program of a `ViewQuietTS` goal in head normal form. -/
elab "vts_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless isVTS t do throwError "vts_head: not a ViewQuietTS goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← IsaWitness.Std.UserView.LiftableCheck.step p
  if p' == p then throwError "vts_head: already in head form"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'))]

macro "vts_step" : tactic =>
  `(tactic| (first
    | exact Prog.ViewQuietTS.done
    | exact Prog.ViewQuietTS.raise
    | (refine vts_call_term ?_ ?_; (· intro _; exact term_of_termB _ rfl); (· intro _; rfl))
    | (refine vts_call_non ?_ ?_; (· intro _; exact not_term_of_termB _ rfl))
    | refine vts_nil_setRegs ?_
    | refine Prog.ViewQuietTS.bump_iff.2 ?_
    | refine Prog.ViewQuietTS.skip_iff.2 ?_
    | refine vts_peek ?_
    | refine vts_choose ?_
    | refine vts_test ?_ ?_
    | (intro _)
    | vts_head
    | split))

macro "vts_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' vts_step))

end IsaWitness.Std.Cycle.Proof.S3ViewTS
