# Base C7 edits (D643): DRAFT for Doug, prepared by l4-fidelity; not landed

Context: C7 allows only rfl theorems in foundational ([F]) code: no tactic proofs and no macro, elab or syntax
commands. The Base vocabulary (signed/pinned text, re-rooted by lane-c in base/lanec 3ee7f93) has 11 hits. Trial
branch `l4/base` (6b5f46be655 in ~/fleet/rw/IsaWitness-l4) carries the edits below.
- Every Base module compiles (A725 core 2, about 23 s for all 15, against the land-1 oleans).
- rwcheck static leaves only `prog_effects` (item 4).
Diffs here are against lane-c's base/lanec. Whitespace, re-rooting and Interface/ paths are D591-type and not
listed.

## 1. `allForms` (Classify.diff): the body changes; the value is unchanged
- Signed: `def allForms : List Form := gen_all_forms%` (an elaborator: a macro in [F], and its 786-element value is
  never text, so C3 undercounts it).
- New: a generated literal list of the 786 constructors in declaration order (tools/base/generate.sh, active
  GENERATORS row).
- The private module `IsaWitness.Base.AllFormsCheck` keeps the signed elaborator verbatim and proves
  `allForms = gen_all_forms%` by `rfl` on every build.

## 2. FormSchema default proofs (FormSchema.diff): three fields lose their default proof
- `lawful_fp : lawful = true → form.isFP = true` (was `:= by first | (intro h; exact absurd h ...) | decide`).
- `raiseKinds_ok : ... (c.prog real x).Raises raiseKinds` (was `:= by intros; exact Prog.raises_all _`).
  `Prog.raises_all` is a non-rfl theorem, and it isn't in Base anyway.
- `invisible_sub : ∀ i ∈ invisible, i ∈ choices` (was `:= by simp`).
Every field's statement is unchanged. A term default can't replace them: these were auto-params (the tactic runs
when an instance is built, with `lawful`/`invisible` known), and a term default is elaborated with them abstract.
So instances supply the three proofs. They are generated in Forms; ct-1 is told:
`lawful_fp := fun h => absurd h Bool.false_ne_true` (non-FP) or `fun _ => rfl` (FP);
`raiseKinds_ok := fun _ _ _ _ _ => Prog.raises_all _`; `invisible_sub := fun _ h => nomatch h` when invisible = [].

## 3. Decidable instances (Readiness.diff, ReadinessCycle.diff): proof style only
Four `instance : Decidable (X r) := by unfold X; infer_instance` become `inferInstanceAs (Decidable <body of X>)`.
Decidable is a subsingleton, so the meaning is unchanged.

## 4. `#isaw_lint` moved, verbatim, to the private module IsaWitness.Base.Lint
132 lines (meta defs plus the elab command); checked verbatim. It is a lint, not vocabulary. Where Forms runs it
follows D630.

## Open (Doug's tooling question, with D630)
`prog_effects` (Base.Interface.Run: macro, syntax, macro_rules): may [F] hold meta-only commands?
