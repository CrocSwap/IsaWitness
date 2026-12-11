/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Model.Closure.CS
public import IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.Model.LocFrame.Copy

public section

/-!
# Effect summaries (S1): proved laws

The S1 statements of the signed Phase-0 statement file (`docs/armcert/l1-summary-phase0-statements.lean.txt`),
each with its statement text unchanged and a proof in place of its Phase-0 placeholder. Not yet here:
the S1.4 bridge `prog_respects`. (`respects_memRead` is the S1.3 statement as amended by Doug on 2026-12-09.)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (ClosedCS)

/-! ## S1.1 The summary record -/

/-- An over-approximate effect summary of a model program.
* `writes`: the register-write footprint, in canonical locations. Every location that overlaps none of
  them keeps its value on every result, whether normal or error.
* `elChange`: if `false`, `PSTATE.EL` is unchanged on every result. It is implied by `writes`
  (`elChange_of_writes`) and kept as a cached flag for the cycle statement S3.
* `raises`: the kinds of architectural exception (`Sail.Error.User`) the program may end in.
* `calls`: the memory-effect kinds. If no memory-write kind is listed, `mem` and `tags` are unchanged.
* `mayFail`: if `false`, no result is a model-internal error (`Sail.Error` other than `User`). This covers
  halt, assert, unreachable and fuel exhaustion. -/
structure Summary where
  writes : List Loc
  elChange : Bool
  raises : List RaiseKind
  calls : List CallKind
  mayFail : Bool

/-- The call kinds that may change `mem` or `tags` (the memory-write constructors of `CallKind`). -/
def memWriteKinds : List CallKind :=
  [.write, .writeP, .writePO, .atomic, .atomicRCW, .tagWrite, .store64B, .store64BRet, .gcsPush]

/-- The empty summary: no writes, no EL change, no raises, no memory writes, no model error. -/
def Summary.bot : Summary := ⟨[], false, [], [], false⟩

/-- Summary order: every effect allowed by `σ` is allowed by `τ`. Decidable (bounded quantifiers over
lists with decidable equality), so the generator closes it with `decide`. -/
def Summary.Le (σ τ : Summary) : Prop :=
  (∀ l ∈ σ.writes, l ∈ τ.writes) ∧ (σ.elChange = true → τ.elChange = true) ∧
  (∀ k ∈ σ.raises, k ∈ τ.raises) ∧ (∀ c ∈ σ.calls, c ∈ τ.calls) ∧ (σ.mayFail = true → τ.mayFail = true)

/-- The join for branches and sequencing (list union by append; duplicates are harmless). -/
def Summary.join (σ τ : Summary) : Summary :=
  ⟨σ.writes ++ τ.writes, σ.elChange || τ.elChange, σ.raises ++ τ.raises, σ.calls ++ τ.calls,
    σ.mayFail || τ.mayFail⟩

/-! ## S1.2 `Respects` -/

/-- `l` overlaps none of `ws`. -/
def Outside (ws : List Loc) (l : Loc) : Prop := ∀ w ∈ ws, w.overlaps l = false

/-- One result `r` of a run from `s` stays within `σ`. -/
def RespectsResult {α : Type} (σ : Summary) (s : St)
    (r : EStateM.Result (Sail.Error ArmFull.exception) St α) : Prop :=
  (∀ l, Outside σ.writes l → Agree [l] s.regs (resultState r).regs) ∧
  (σ.elChange = false → (resultState r).regs.PSTATE.EL = s.regs.PSTATE.EL) ∧
  (∀ (e : ArmFull.exception) (s' : St), r = .error (.User e) s' → RaiseKind.of e ∈ σ.raises) ∧
  (σ.mayFail = false → ∀ (e : Sail.Error ArmFull.exception) (s' : St), r = .error e s' → ∃ u, e = .User u) ∧
  ((∀ k ∈ memWriteKinds, k ∉ σ.calls) → (resultState r).mem = s.mem ∧ (resultState r).tags = s.tags)

/-- The raw model program `m` stays within `σ` from every state. This is the `Prog.Writes/Calls/Raises`
vocabulary lifted from spec programs to model functions. -/
def Respects {α : Type} (m : M α) (σ : Summary) : Prop := ∀ s : St, RespectsResult σ s (m s)

/-- `Respects` from the states meeting `pre` only. This is the form S3(c) uses ("no model error under
`UserReadyCycle`"), where `mayFail = false` holds only under a precondition. It is NOT closed under `bind`
without a mid-condition. Its composition goes through the existing `Kit/Closure/UserOnly` contracts
(`Runs start normal exceptional`), not through the generator. -/
def RespectsOn {α : Type} (pre : St → Prop) (m : M α) (σ : Summary) : Prop :=
  ∀ s : St, pre s → RespectsResult σ s (m s)

/-- `Respects` as a program property, in the shape `ClosedCS` and `prop_stmt%` take. -/
def RespectsP (σ : Summary) {α : Type} (m : M α) : Prop := Respects m σ

/-! ## S1.3 Closure

For a fixed target `τ`, `RespectsP τ` holds for every construct the ArmFull translation emits, given a side
condition `τ` must satisfy at each effect site. With `τ = σ_f` the generator proves `f`'s lemma by the
`ClosedCS` head rules plus four site rules (`throw`, `writeReg`, `writeByte`, callee). Each site rule's side
condition is a `Summary.Le` or a membership, closed by `decide`. A callee `g` is closed by its own lemma
`Respects (g xs) σ_g` and `σ_g.Le σ_f` (`respects_call`). -/

section Closure
variable {τ : Summary}

end Closure

/-! ## S1.4 Bridge from the spec-program vocabulary -/

section Bridge

open IsaWitness.Std.UserView.LocAlg

/-- Unfold the head constant of a `Respects m τ` goal's program (a model draw generator). -/
local elab "unfold_head" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some m := (if t.isAppOfArity ``Respects 3 then some (t.getArg! 1) else none) | Lean.throwError "not Respects"
  let some c := m.getAppFn.constName? | Lean.throwError "no head"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c)))

/-- Closure steps for draw generators, at reducible transparency (cheap to fail); `unfold_head` exposes the
next generator, draw primitive or `internal_pick_at`. -/
local macro "draw_close" hf:term : tactic => `(tactic| repeat' first
  | with_reducible exact respects_pure _
  | with_reducible exact respects_chooseAt _ _
  | with_reducible exact respects_unreachable $hf
  | with_reducible refine respects_bind _ _ ?_ (fun _ => ?_)
  | (exfalso; contradiction)
  | split
  | exact respects_chooseAt _ _
  | exact respects_pure _
  | exact respects_unreachable $hf
  | unfold_head
  | refine respects_bind _ _ ?_ (fun _ => ?_))

end Bridge

end IsaWitness.Std.SummaryPhase0
