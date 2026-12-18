# Callee summaries (D2309): C3 `lean_dec_ref_cold` Local path, open items (not hidden)

Owner of this file: l6-contract. C3 modules: `Release/TwoRun/CalleeSummary/DecRef/*` and
`Release/Export/CalleeSummary/DecRef/Spec.lean`. Callee summaries are library (not citable) until
a caller composition cites them.

| Id | Obligation | Status | Owner |
|---|---|---|---|
| O-Reloc | **Load-base normalisation.** C1 Push, C2 Alloc and C3 DecRef state PCs, code images and literal addresses (C3: the page-map slot `0x473e00`) as link addresses (base 0). The signer is PIE: at run time PC = b + link. Needed at the caller composition: one generic relocation lemma, "a PIE image at base b runs as the base-0 image with PCs and literal addresses shifted by b", for position-independent code (PC-relative `b`/`bl`/`b.cond`/`cbz`/`adrp` only; `adrp` is already base-generic, `Step.adrpX8At`). If the composition instead needs the summaries restated per base, that is a statement change: stop and ask Doug (boss D2437). | OPEN | surge (after the ADRP land) |
| O-LdrReg | Steps 24/25 (`ldr x8, [x8, x9]`, `ldr x0, [x8, x10, lsl #3]`): `DecRef.Site` is `True` there until the register-offset load kit (`Step.LoadR`, `LineCert.LdstR`) lands; then `siteLoadR` replaces it and the two steps use `loadRStepR`. | OPEN (kit on conc/ldr-reg, placement pending boss) | concurrency, then l6-contract |
| C-Adrp | Step 18 (`adrp x8, 0x473000`): `Step.adrpX8At` at base 0. | closed by surge (`surge/kitl1-adrp`, picked onto l6c/c3) | surge |
| C-Bl | Step 17 (`bl mi_free`): BL's `gcsPush` in the rebuild avoid obligation, `DecRef.AvoidBl.formAvoidsOkPL_bl`. | closed | l6-contract |
| C-Spec | `DecRef.Spec` against the code: every Local guard follows from `Entry` (`DecRef.Guards`). | closed | l6-contract |
