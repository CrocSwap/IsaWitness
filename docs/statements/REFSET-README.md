# Signed-statement reference set, v2 (after D555, D559, D577, D583): SIGNATURE PACKAGE for Doug

l4-fidelity-b1c4, 2026-12-13 00:50Z; D559 fixes 01:02Z; D577 02:53Z; D583 02:57Z. GB10 `~/fleet/sprint/rewrite/statements-refset-v2/`, uncommitted. It goes to
`docs/statements/current/` on `rewrite` in phase A.

**Source and method:**
- Extracted from IsaWitness main **952f4b71395** by `stmtx.py` using `refspec.tsv`.
- Theorem proofs are elided and definitions kept whole. `SHA256SUMS` covers every file.
- `PROVENANCE.md` lists the 89 Doug decisions on statements from the D-log.

## Doug's answers (D555) and what changed

| Q | Doug | Change in this set |
|---|---|---|
| 1 | The STRONGER S3: `S3ClassifiedScopedV2` / `s3ClassifiedFullV2` is the S3 spec | `s3-scoped-v2` now includes the definitional chain of the signed text (below). Thin S3 moved to V2 (`new-card/S3ThinV2.lean`) |
| 2 | L2 `gb10_cycle` is re-signed once the thin statements exist | No change yet: re-sign after the thin statements land. `l2-gb10` holds the four chip theorems on main |
| 3 | Retire the string-ledger card; the 20-Prop card is the new shape, to be signed | `new-card/CardV2.lean` is the shape to sign. `l1-card` (the ledger) is kept only as the retired reference |
| 4 | The full S1 law set, verbatim, in the card | The card now has all 27 Laws/Core theorems plus `prog_respects`, 28 in all (before: 16, so 12 were missing) |
| 5 | A reviewer diffs the set against the signed packet hashes before Doug reads it | Requested from runtime-arch (outside l4-fidelity) |

## Files

## SIGNATURE PACKAGE (D583): for Doug, via boss

**What Doug signs:**
1. **S3 V2**: `s3-scoped-v2.lean.txt` (sha256 f4f4d2efc711a656…), i.e. `S3ClassifiedScopedV2 @LandScopeQ357S` and
   `s3ClassifiedFullV2` with the full scope chain, over the `S3Hyp`/`S3HypBase` of `cycle-s3-s7.lean.txt`
   (1c7cafd436ea0e5d…), which now includes `mte4PAuth2`.
2. **The card**: `new-card/CardV2.lean` (6faead7b3a14a862…), 18 fields. With it:
   - `new-card/S3ThinV2.lean` (649be1ebc6beb5f3…, thin S3 V2: `canon` abstracts `fullInventory`, repacks proved);
   - `new-card/SignedProps.lean` (6ae04ee160b05a4c…, S4/S5/S6/S7c as Props in their corrected signed forms).
3. **The 5 corrected texts** (D583 + D590, one-line diffs against the previous signed freeze in `D583-DIFFS.md`):
   - (1) S5 `btypeUpdate`: premise "not ERET" (the model's check).
   - (2) `ExceptionOutcome` FAR guarded by `reportsFar` (Doug's 2026-12-10 `ExceptionOutcomeFrom` text). This governs
     S6 and also S4's exception branch, which uses the same definition.
   - (3) S4 `s4_fetchInstr` gains `syncCfg : UserView.CycleSynchronousEntryConfig s.regs`.
   - (4) `S3HypBase.mte4PAuth2` (decision 133, ratified).
   - (5) D590: `SubFootprints` without the proof field `sve_keeps_v`; `entrySub` keeps only sve/brbe/spe. `mz_keeps_v`
     leaves the set (now a ModelIface theorem). No signed conclusion reads the field (refset and v10 grep).
     `vocabulary.lean.txt` is now 1131 lines.

**Not in this package:**
- the L2 `gb10_cycle` re-sign and its sats and negative control (D555 2; their signed text is in
  `signed-restored.lean.txt` for reference);
- S7c (signed; an open obligation).

**Checks:**
- `new-card/check_d577.out`: 0 mismatches.
  - SignedProps equals the refset texts: the 4 statements plus `EndOfInstructionPost`/`ExceptionOutcome`/`FetchOutcome`.
  - The thin `S3HypG` fields (87 lines) equal the refset `S3HypBase` with `fullInventory` → `canon`.
- `verbatim_check.out`: 0 mismatches.
- `card_of_exports`: std axioms.
- A725 core 2: SignedProps 2.6 s, S3ThinV2 1.9 s, CardV2 1.3 s, CardAssemblyV2 1.3 s.
- The names the corrections introduce (`reportsFar`, `CycleSynchronousEntryConfig`) are carried in
  `vocabulary.lean.txt`.
- `LandScopeQ357` (unsigned, configured variant) is dropped from the set.
- The previous version is in `prev-0252Z/`.

**How this package is to be read:**
- It is a review of the extract, not a byte diff against the original packets: their blobs are not in the repo,
  only the `.sha256` chains.
- runtime-arch's review (D559) is applied.
- The 10 docstrings that differ from the freeze are listed below. They are probably amended wording and are left
  as in the source.

## D577 (Doug 2026-12-13): the signed text governs; S3 = V2 only

| file | lines | sha256 (16) | status |
|---|---:|---|---|
| `s1-summary.lean.txt` | 182 | c092ec5c00355d8f | SIGNED (A e7c8f14a) + S1.3 |
| `cycle-s3-s7.lean.txt` | 635 | 59bf611613fbf3ef | SIGNED (B 331fee2d) + amendments. D577: `S3ClassifiedA` removed (retired); S4/S6 restatements removed; `EndOfInstructionPost.btypeUpdate` back to the signed premise; `S3HypBase.mte4PAuth2` removed (decision 133 unratified) |
| `signed-restored.lean.txt` | 200 | b14e3ebd94b4149c | **NEW (D577)**: verbatim from the signed freezes. `FetchOutcome`, `s4_fetchInstr`, `s6_exceptionEntry`, `s7_decoder_coverage` (cycle-phase0); L2 `S3RunHyps(Base)`, `gb10_cycle`, its two sats, `KeptCondition(s)`, `gb10_negativeControl` (re-sign pending, D555 2: they name the retired `S3Conclusion`, so they are restated over V2 at the re-sign) |
| `s3-scoped-v2.lean.txt` | 255 | dea0931aad8e20ec | **TO SIGN**: S3 V2. Its `S3Hyp` is now the signed one, without `mte4PAuth2`: see finding F4 |
| `vocabulary.lean.txt` | 1141 | 381d11c0e16a546d | definitions the set uses outside the pinned files (exact cone, re-run after D577: closed) |
| `PINNED.txt` | 35 | | sha256 pins, now also `Cycle/NonInventory.lean`. Its generated `nonInventoryRoots*` table is pinned; `NonInvRoot`/`OutsideInventoryEnabled` are carried as text |
| `archfacts-c1-c3.lean.txt` | 302 | 4207a0e2fe631a2f | SIGNED (ed47ca23) + C1/C2 amendments |
| `l2-gb10.lean.txt` | 51 | 75e426e0d7bb0bfa | SIGNED (20e83906) |
| `l1-card.lean.txt` | 40 | 82c468048f7c2569 | RETIRED ledger, reference only |
| `new-card/CardV2.lean` | | 6faead7b3a14a862 | **TO SIGN**: the card. 18 fields: S1 lattice/rules/`prog_respects`, S3 V2 (thin), S4/S5/S6 as signed, S7a/b/decode-agrees, S7c as signed, C1–C3 ×7 |
| `new-card/S3ThinV2.lean` | | 5f23ac848bf0f5e4 | thin S3 V2. Self-contained now (V1 `S3Thin.lean` removed); `S3HypG` = signed `S3HypBase` with `canon` |
| `new-card/SignedProps.lean` | | b86b2826409b46ba | signed S4/S5/S6/S7c as Props, plus the signed `EndOfInstructionPost`/`FetchOutcome` (generated from the freeze) |

**Checks:**
- `new-card/check_d577.out`: 0 mismatches.
  - The 4 signed Props equal the freeze headers.
  - The 2 copied definitions equal the freeze.
  - The thin `S3HypG` fields (83 lines) equal the refset `S3HypBase` fields with `fullInventory` → `canon`.
- `verbatim_check.out`: 0 mismatches.
- `card_of_exports`: std axioms. S4/S5/S6/S7c enter as hypotheses: none is proved today in its signed form.
- The previous version is in `prev-0102Z/`.

**Provability findings (sent to boss; spec unchanged):**
- **F1** S5 `btypeUpdate` with the signed premise is likely false: no premise excludes ERET, and the model skips the
  BTYPE copy for ERET.
- **F2** S6 is likely false for SP-alignment: FAR is UNKNOWN by Doug's own amendment, but that amendment was applied
  only to `ExceptionOutcomeFrom`.
- **F3** S4 is probably unprovable without the entry configuration (`CycleSynchronousEntryConfig`).
- **F4** S3 V2 over the signed `S3Hyp` (no `mte4PAuth2`) is false at MTE4 ∧ ¬PAuth2 (model assert; D-log entry 50).
- **F5** S7c: open obligation, no evidence of falsity.
- **F6** gb10 sats: need re-proof. `gb10_negativeControl`: never proved.

## D559 fixes (runtime-arch review, `~/fleet/sprint/rewrite/refset-review-runtime-arch.md`)

### (a) Self-contained
- **Method:** an exact olean cone (`RefConeBody.lean`, `genrefcone.py`, `cone2spec.py`; read-only, 20 s).
  - Roots: every declaration of the set, plus the built definitions that the unbuilt V2 text references
    (`cone-seeds.tsv`).
  - It walks types and non-theorem values down to the model and core.
  - Leaves: `fullInventory`, Forms, and the PINNED files.
- **Result:** 157 declarations to carry: 980 lines as text in `vocabulary.lean.txt`, plus `Chip/GB10/Data.lean`
  (662 lines of chip data, pinned).
- **Check:** re-running the cone with `vocabulary` as roots leaves only projections of carried structures and the
  pinned chip data. **The set is closed.**
- **PINNED** (`PINNED.txt`, sha256 and line count each):
  - Base.Schema.Defs, Base.Inventory.Defs (generated, 8.9k lines);
  - the Kit.Translate spec, Equiv and View files;
  - Base.Features and Base.Regime Defs, Kit.UserView.Defs, Model.Closure;
  - S7Inventory (`fullInventory`, generated);
  - Chip/GB10/Data.
  They are foundational or generated vocabulary. A reviewer pins them by hash instead of reading 12k lines.
- **Not covered by the cone:** the V2 definitions in modules unbuilt in v10cold. Their closure is the manual one
  above; all 28 names are present.

### (b) PROVENANCE
- An addendum lists signed-batch decisions 14–19, 45, 48 (A), and 133 (with no ratification found), with full
  old-repo commit hashes.

### (c) Docs
- The 5 dropped field and constructor docs are restored verbatim from the signed text (`restore_docs.py`).
- A full docstring diff (`docdiff.py`, every signed declaration) found **17 more dropped declaration-level docs**,
  also restored verbatim. The set and the signed text now have the same docs everywhere except 10 that differ:
  `LdxpOverlap128Word`, `S3Conclusion`, `allForms`, `callKindWrites`, `excludedForms`, `gb10_cfg`,
  `gb10_userReadyCycle`, `matchesForm`, `s7_classify_complete`, `s7_classify_sound`.
- These 10 are probably amended wording and are left as the source has them, for the reviewer.
- The restored docs are the only places where the set differs from source text.

### Open, with Doug (not resolved here, per boss)
1. The `EndOfInstructionPost.btypeUpdate` premise.
2. The S4 restatement (including the rejected `s4_fetchInstr_fault`).
3. The S6 receipt restatement.
4. S7c `s7_decoder_coverage` dropped.
5. The `mte4PAuth2` amendment (decision 133).
6. `gb10_cycle` sats and the negative control.

### `s3-scoped-v2`: what was added
The signed text `S3ClassifiedScopedV2 @LandScopeQ357S` depends on the definitions below. The v1 extract named
`LandScopeQ357S` and `CfgScope` but not the definitions beneath them. Added (closure taken by `scopeclosure.py`, a
source-level tool restricted to `Std/Cycle`, then checked by hand):
- `WitnessedRetry` (with `allForms`, `matchesForm`);
- `LandScopeQ357S` → `LandScopeQ` → `CallScopeQ` → `SysImpScope`/`SysImpOut`, `SysTagZeroScope`/`SysTagZeroOut`;
- `ExtraImpQS0` → `SysRWScopeNoEnc` → `NotImpDefEnc`, `NotPmuTempxtEnc`, `NotGicTempxtEnc`, `NotDbgTempxtEnc`;
- `PmxevReadQ` → `PmxevReadScope` → `NotPmxevCntrEnc`;
- the `CfgScope` atoms `enSpmAtom`, `pmuSwAtom`, `tdccAtom`.

All 28 named declarations are present (checked). The scope chain is small, 14 definitions and about 40 lines.

**For the reviewer:**
- `LandScopeQ357` (the configured variant, not signed) is still in the extract without its `LandScopeQS`.
- The `S3Hyp` field vocabulary (`S3Words` etc.) is file-level in `cycle-s3-s7`, as in v1, not closed transitively.

## New card and thin S3 V2: typechecked stand-ins (v9/v10 tree, std axioms, no sorry)

**`S3ThinV2.lean`:**
- The V2 statement modules are not built in v10cold: about 1,100 unbuilt proof modules sit under
  `S3PartTakenFinalScopedImp`. So their 9 statement definitions are copied in.
  `verbatim_check.py` compares each copy with its source: **0 mismatches** (`verbatim_check.out`).
- Thin `S3ClassifiedV2G canon S` abstracts `fullInventory` (the `invCanon` field) and nothing else.
- Repacks, both directions: `v2_signed_of_generic` / `generic_of_v2_signed` (thin ⇔ signed `S3ClassifiedScopedV2 S`).
- `full_v2_signed_of_generic` derives the verbatim type of `s3ClassifiedFullV2` from thin V2 plus Forms'
  `witnessedRetry_full`.

**`CardV2.lean`:**
- `structure Card S` with 21 fields:
  - S1: lattice (6) + rules (21) + `prog_respects`;
  - S3 V2 (`∃ canon`, total outside `excludedForms`, every retry target witnessed, thin V2);
  - S4 ×4, S5, S6 ×2, S7 ×3, C1–C3 ×7.
- The run scope `S` is a parameter in the stand-in only, because `LandScopeQ357S` is unbuilt. In the rewrite it is
  `Card @LandScopeQ357S`, with the scope chain above in Cycle [F].

**`CardAssemblyV2.lean`:** `card_of_exports` builds the card from the signed V2 statement, `witnessedRetry`, totality,
the existing S1/S4–S7 theorems and C1–C3. It uses `import all` of S7Complete (stand-in only, as in v1).

## Items needing Doug's signature
1. **S3 V2**: `s3-scoped-v2.lean.txt` (acd8af84f2b19745), i.e. `S3ClassifiedScopedV2 @LandScopeQ357S` and
   `s3ClassifiedFullV2` with the scope chain.
2. **The card**: `new-card/CardV2.lean` + `new-card/S3ThinV2.lean` (field list above; S3 enters thin, derived
   verbatim in Release.Signed).
3. **L2 `gb10_cycle`**: the re-sign follows once the thin statements exist (D555 2). It is not in this package.
