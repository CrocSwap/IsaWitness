# IsaWitness v9 limitations

## Scope
- The 771-form inventory and the observation equations do not certify any instruction end to end.
- Per-form step proofs are deferred.
- The value, instruction-class, generator, physical-memory and walk layers are not included.
- Proofs about programs and libraries are not included.

## The frozen model's source and choices
- **Source vintage.** The model is translated from the March 2023 Arm A-profile architecture sources. It keeps the behavior of that release, including issues that Arm fixed later.
- **Known issue: stage-2 overlay flag.** In classic stage-2 direct permissions, an inactive overlay flag can be left unspecified. Arm's 2026-06 and 2026-09 sources initialize it to false.
  - A consumer that relies on inactive-overlay behavior on that path must state, as a premise, that the flag is false at every reached invocation.
  - The regeneration check is tracked in [NEXT-REVISION](../NEXT-REVISION.md).
- **Runtime choices.** Recorded runtime choices and source corrections are part of the frozen semantic target.
- **Real arithmetic.** Real arithmetic executes over exact rationals, and square roots are supported only when exact. Both have explicit domain limits.
- **Excluded instructions.** Scalar `FSQRT` (`fsqrt_float_aarch64_instrs_float_arithmetic_unary`) is the one
  inventory form without a `FormWitness` (785/786 witnessed; Doug, 2026-12-09). The pinned model computes the root
  with `sqrt_real`, which raises the Sail-internal `RealInexact` error on every inexact root
  (`UserView.fsqrt_two_realInexact`), and the specification `Prog` cannot express that error without a `Schema`
  change. L1 names the exclusion as `Std.Cycle.excludedForms`. S7b (`classify_complete`) and S3 cover the form only
  through their partial-`inv` hypotheses. Runtime optimizations do not certify FSQRT instructions. A `ModelDefect`
  case for `RealInexact` is to be revisited after the rest of L1.

## Finite evidence
- The ledger keeps 441 partial forms.
- Selected ordered traces keep 2 mismatches, both ordinary CSDB/SSBB trace differences, and 32 partials.
- Architectural comparisons keep 65 partials.
- The finite report projections retain their historical inputs and model contexts. [v9 transfer scope](../evidence/model-equivalence/README.md)

## Diagnostic strings
Generated assertion messages carry source locations as stable relative paths (`sail-arm/…`, `armcert/…`).
- The preceding public model normalized 2,244 diagnostic literals across 306 modules. The v9 manifest pins the current canonical source bytes.
- The messages are inert data: no file read, include or evaluation hook uses them.

## Distribution
- Upstream runtime permissions are still unresolved ([lean-sail#24](https://github.com/rems-project/lean-sail/issues/24)).
- The release is therefore source-only: the runtime is fetched from upstream at a pinned commit and checked against hashes, and you build locally.
- No prebuilt runtime, model or native cache is distributed. Model-generated code contains runtime specialization bodies, so a model cache would not be free of runtime code.
- Software Heritage archival of the pinned runtime commit is unconfirmed.
