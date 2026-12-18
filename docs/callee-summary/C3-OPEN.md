# Callee summaries (D2309): C3 `lean_dec_ref_cold` Local path, open items (not hidden)

Owner of this file: l6-contract. C3 modules: `Release/TwoRun/CalleeSummary/DecRef/*` and
`Release/Export/CalleeSummary/DecRef/Spec.lean`. Callee summaries are library (not citable) until
a caller composition cites them.

| Id | Obligation | Status | Owner |
|---|---|---|---|
| C-Reloc | **Load base (Doug D2440: base-parametric).** `DecRef` is stated at a load base `b` (`Ok.bAl`: 4K-aligned; `Ok.bLo`: the used span low): `entry`, `mfEntry`, `retMf`, the page-map slot `b + 0x473e00`, `adrp`'s value `b + 0x473000` and both code images move with `b`; `summary α b`, `holds … α b`. C1 Push and C2 Alloc follow in their own lanes. | closed for C3 (`DecRef.holds`) | l6-contract |
| C-LdrReg | Steps 24/25 (`ldr x8, [x8, x9]`, `ldr x0, [x8, x10, lsl #3]`): `siteLdR` sites (`Step.siteLoadR_of_view`, `DecRef.SitesM.site_24/25`) and `Step.loadRStepR` steps (`DecRef.LoadsR`). | closed | l6-contract |
| C-Adrp | Step 18 (`adrp x8, 0x473000`): `Step.adrpX8At` at base `b`. | closed by surge (`surge/kitl1-adrp`, picked onto l6c/c3) | surge |
| C-Bl | Step 17 (`bl mi_free`): BL's `gcsPush` in the rebuild avoid obligation, `DecRef.AvoidBl.formAvoidsOkPL_bl`. | closed | l6-contract |
| C-Spec | `DecRef.Spec` against the code: every Local guard follows from `Entry` (`DecRef.Guards`). | closed | l6-contract |
| C-Holds | **`DecRef.holds`** (`Holds … (summary α b)`, std3): the 46-cycle Local run (`DecRef.Run.localRun`), its return (`ReleasedX`, ABI/system/memory frames, `BTYPE = 0`, quiet, `Resumes`), entry facts and footprint writability. Heap post: `Rep.Heap.local_free_preserves` (port of lean-runtime 6c128c6 `LocalFree`, live/owned target) via `DecRef.Rooted.released`. Export cone: `Export/CalleeSummary/DecRef/Local{Run,Holds}` (boss D2469). | closed | l6-contract |
| N-Post | The summary's `Post` is `DecRef.ReleasedX` = `Spec.Released` over LOW heap readings (`LowVAs`), as `Alloc.AllocatedX` (the trace invariant's EL0 view covers low addresses only). `Spec.Released` without `LowVAs` is not proved. | noted (as C2) | l6-contract |
| N-Pre | `summary`'s `Pre` takes the machine facts `(chosen b s).Ok` (guards, alignment, the loads' values, code images), `RetOk` and `Inv … 0` beside the Spec's `PreAt … Local` (as C2's `Pre`); `DecRef.Guards` derives the guard values from an `Entry` reading. | noted (as C2) | l6-contract |
