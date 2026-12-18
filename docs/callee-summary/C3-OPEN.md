# Callee summaries (D2309): C3 `lean_dec_ref_cold` Local path, open items (not hidden)

Owner of this file: l6-contract. C3 modules: `Release/TwoRun/CalleeSummary/DecRef/*` and
`Release/Export/CalleeSummary/DecRef/Spec.lean`. Callee summaries are library (not citable) until
a caller composition cites them.

| Id | Obligation | Status | Owner |
|---|---|---|---|
| O-Reloc | **Load base (Doug D2440: base-parametric).** The summaries are stated at a load base `b` (4K-aligned, no wrap); the link-address form is `b := 0`. Plan: surge builds the generic PIE kit (`KitPie`, P1); C3 `DecRef` is restated at `b` (P2): `entry`, `mfEntry`, `retMf`, the page-map slot (`b + 0x473e00`), `adrp`'s value (`b + 0x473000`, `Step.adrpX8At` at base `b`) and the two code images move with `b`; PC-relative branches are base-invariant. C1 Push and C2 Alloc follow in their own lanes. | OPEN (target fixed by D2440; DecRef restatement in progress) | surge (KitPie), l6-contract (DecRef at `b`) |
| O-LdrReg | Steps 24/25 (`ldr x8, [x8, x9]`, `ldr x0, [x8, x10, lsl #3]`): `DecRef.Site` is `True` there until the register-offset load kit (`Step.LoadR`, `LineCert.LdstR`) lands; then `siteLoadR` replaces it and the two steps use `loadRStepR`. | OPEN (kit on conc/ldr-reg, placement pending boss) | concurrency, then l6-contract |
| C-Adrp | Step 18 (`adrp x8, 0x473000`): `Step.adrpX8At` at base 0. | closed by surge (`surge/kitl1-adrp`, picked onto l6c/c3) | surge |
| C-Bl | Step 17 (`bl mi_free`): BL's `gcsPush` in the rebuild avoid obligation, `DecRef.AvoidBl.formAvoidsOkPL_bl`. | closed | l6-contract |
| C-Spec | `DecRef.Spec` against the code: every Local guard follows from `Entry` (`DecRef.Guards`). | closed | l6-contract |
