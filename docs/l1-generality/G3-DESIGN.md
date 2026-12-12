# G3 design: IMPDEF answers as implementation-model parameters

Status: DRAFT for boss review (D483, queue `l1generality.tsv` row G3). Design only: nothing here is built, and no
statement, proof or model file changes. Author: pipeline, 2026-12-12. Base: IsaWitness main `b5525dc357a` (model v9
plus `model/sources`); v10 is `l4-fid/model-v10-src` `f242981fde` (patch 012 only).

## 1. Recommendation in brief

1. **Mechanism: a model configuration register read by the IMPDEF tables** (option A below). An IMPDEF answer
   becomes a field of the machine state that no model function writes. It is the mechanism the model already uses
   for 87 of its IMPDEF table entries (20 of them with a model call site) and for all 259 features, so no new proof technique is needed.
2. **Two model bumps, not one per group.** v11 converts the 8 FP-trap answers and proves the path end to end.
   v12 converts every remaining fixed answer at once, with one new L1 premise that pins the not-yet-generalised
   ones to today's constants. Groups are then generalised by deleting conjuncts of that premise, with no further
   model change.
3. **The interface is one small definitions module**: a record of answers, a projection from the register file, and
   the "today's constants" predicate. L2 supplies GB10's answers as a per-core table, the same way it supplies features.
4. **Estimate**: FP-trap complete in about 2 working days of fleet time, of which about 4 hours is machine time
   for regeneration, the Isla re-run and the cold rebuild. All groups: about 2 more weeks, dominated by the proofs
   of the second arm of each answer, not by the mechanism. Details in section 6.

Decisions needed from boss/Doug are listed in section 8.

## 2. What exists today (reuse search over main)

| What | Where | Use for G3 |
|---|---|---|
| The three IMPDEF tables: 337 + 19 + 29 entries | `model/ArmFull/Fn` (`ImpDefBool`, `ImpDefInt`, `ImpDefBits`), source `model/sources/inputs/sail-inputs/09-impdefs.sail` | the only place a fixed answer lives; one Sail file to patch |
| 87 entries that already read a configuration register (20 with a call site) | `C40_IMPDEF_BOOL_0..8`, `C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS` (`23-`, `24-armcert-*-config.sail`), `NUM_PMU_COUNTERS`, `__supported_pa_size`, `FEAT_*_IMPLEMENTED`, ... | **the precedent for option A**: declared `register X : bool = undefined`, read with `readReg`, never written |
| Six stubs made profile-driven | modsys patch 003 (`HaveEL`, `HaveAArch32EL`, `HasArchVersion`, ...) | precedent for changing 09-impdefs by a numbered patch, with its cost: about 2,170 call-shape diffs because the functions became effectful. IMPDEF lookups are already effectful (`SailM`), so G3 has no such diff |
| IMPDEF census | `Std/Arch/Census/ImpDef.lean`, generator `gen/old-isawitness/stdlib/tools/census/gen_impdef.py` | must be regenerated at each bump; needs two fixes (section 9) |
| G1 table and its generator | `docs/l1-generality/l1-assumptions.tsv`, `tools/l1_generality/gen_table.py` | lists every entry with answer kind and call sites; re-run after each bump shows a converted entry as `register` |
| Grouping of the fixed answers | `docs/l1-generality/impdef-groups.tsv`, `tools/l1_generality/impdef_groups.py` (new with this doc) | section 5 |
| GB10 chip data | `IsaWitness/Chip/GB10/Data.lean` (`implementedX925`, `implementedA725`: per-core feature tables), generator seeds in `packages/Chip/gen/gb10` | where GB10's IMPDEF answers go, per core |
| FP-trap proof site | `Std/Forms/ScalarFP/Exception.lean:201` (`trappingSupported_run : __IMPDEF_boolean "Support trapping of floating-point exceptions" s = .ok true s := by rfl`), model in `ScalarFP/Exception/Defs.lean:102` | the single lemma through which the ScalarFP proofs use the constant |

Numbers from the scripts: 151 model-fixed rows in G1 = 145 table constants with at least one model call site
+ 6 stubs. Those 145 have 4,547 call sites in the model (4,228 of them are one answer, `EL3 trap priority when
SDD == '1'`, asked by every system-register handler). Proof files under `IsaWitness/` name an IMPDEF string in 80
files; 228 of those references are to one of the 145 (each is a step that relies on the constant today).

## 3. Mechanism options

How does generated model code obtain an IMPDEF answer?

| | A. Configuration register (recommended) | B. Oracle draw | C. Lean parameter (typeclass or explicit argument) | D. Statement-only parameter |
|---|---|---|---|---|
| What changes | `09-impdefs.sail`: `return(true)` becomes a read of a register declared in a new ArmCert Sail file. Regenerate. | The entry draws `undefined : bool` at each call | The Lean backend threads a parameter through generated definitions | Nothing in the model; L1 statements take a record and assume it equals the model's constants |
| Semantics | One value per machine state, constant because nothing writes it | A fresh value per call: one instruction could see two answers. Wrong for IMPDEF (the C47 source says so: "fixed per execution; no per-call nondeterministic draw") | Correct | Not generic: covers only implementations that answer as the model does |
| Generator | none (plain Sail; no backend patch) | none | new backend patch; every one of the 36,734 definitions that reaches an IMPDEF lookup changes signature | none |
| The 1,555 `Fn` modules | text changes only in the table definitions and the register declarations; all modules rebuild because `Regs` gains a field (cold model build: 312 s on GB10, measured in R6) | text changes in the tables | text changes almost everywhere | none |
| Proof tactics | none new: `readReg` of an unwritten register, as for `featureAt` and the C40 registers | needs "same draw every time" reasoning that does not exist | every lemma about a model function restated | none |
| L1 statements | quantify for free: a theorem over all states is a theorem over all answers | cannot express "GB10 answers false" except as a premise on the oracle | explicit `∀ p` | adds a premise, removes nothing |
| L2 | a fact about GB10 states, like a feature | - | an instance | - |
| Verdict | **recommended** | rejected: unsound reading of IMPDEF | rejected: cost out of proportion, and an `opaque` global variant cannot be given a GB10 witness | useful only as the interface shape; it is what section 4 defines on top of A |

### Option A, two layouts

* **A1: one register per answer** (`C40` style). 145 new constructors of `Bank_Bool` / `Bank_Int` / the bit-vector
  banks. Every read- and write-scope list that names registers one by one grows (today 6 files name the C40
  registers, 9 names each).
* **A2: one struct register** `ARMCERT_IMPDEF : ArmCertImpDef`, with one field per answer (as `PSTATE : ProcState`).
  One location in footprints and scope lists however many answers there are; "never written" is one lemma; and the
  generated Lean structure `ArmCertImpDef` is the parameter record itself.

A2 is the better interface. It has one unverified point: that the Lean backend emits a struct register with an
`undefined` initial value without a new `undefined_T` generator entering the closed `ModelGen` enumeration. That is
a tiny-file generator probe (minutes, like the D464 probe). **Recommendation: A2 if the probe passes, else A1.**
The rest of this design does not depend on the choice: section 4's interface hides it.

### What "IM-generic" means here

The implementation model (IM) is generic across chips, per-core differences are modelled inside it, and no core is
pinned. For IMPDEF answers that gives three requirements, and option A meets them:

1. **L1 says nothing about the answer.** The cycle theorem holds for every value of the parameter register, so for
   every implementation's answers.
2. **The answer belongs to the PE, not to the chip.** GB10 has two core types (X925, A725). The register is
   per-PE state, and L2 states GB10's answers as a per-core table: `impDefOf s.regs ∈ gb10ImpDefs` where
   `gb10ImpDefs = [x925, a725]`. A program that migrates between core types sees one member of that set in each
   cycle. Where both cores agree (expected for FP trapping; to be measured), the set is a singleton for that field.
3. **Within one cycle the answer is fixed**, because no model function writes the register. Across cycles L6 may
   assume only membership in the chip's set, never equality between two cycles.

## 4. Thin interface

One definitions-only module, `IsaWitness.Std.Base.ImpDef.Defs` (foundational once committed; H6: definitions apart
from proofs; rule 7: amendments are new modules `...ImpDef.V2.Defs`, never edits).

```lean
/-- The IMPDEF answers L1 is generic in. With layout A2 this is the model's own `ArmCertImpDef`. -/
structure ImpDef where
  fpTrapSupported : Bool          -- "Support trapping of floating-point exceptions"
  fpTrapIOE fpTrapDZE fpTrapOFE fpTrapUFE fpTrapIXE fpTrapIDE : Bool   -- FPCR trap-enable bits writable
  fpexcTrapSupported : Bool       -- AArch32 FPEXC32_EL2 form
  -- v12 adds the remaining fields, in a new version of this structure

/-- The answers a register file carries. -/
def impDefOf (r : Regs) : ImpDef

/-- The constants model v9/v10 had: what every existing proof silently assumes today. -/
def ImpDef.upstream : ImpDef
```

Proof modules (separate, not foundational):

* `ImpDef.Read`: one generated lemma per answer, `__IMPDEF_boolean "<name>" s = .ok (impDefOf s.regs).<field> s`.
  It replaces every by-`rfl` lemma such as `trappingSupported_run`; proofs cite it and never unfold the table.
* `ImpDef.Frame`: the register is in no write footprint, so `impDefOf t.regs = impDefOf s.regs` across a cycle.

L2 (`IsaWitness.Chip.GB10`):

* `Data.lean` gains `impDefX925`, `impDefA725 : ImpDef`, from measurement (section 6, step 6) or from the Technical
  Reference Manual where EL0 cannot observe the answer. Each is a chip fact with its evidence, like a feature bit,
  so each is new trust that Doug decides.
* `Gb10ImpDef r : Prop := impDefOf r.regs = impDefX925 ∨ impDefOf r.regs = impDefA725`, added to the L2 discharge of
  `ChipPremises` as a new version.
* Non-vacuity: the existing GB10 witness states (`WholeCycleV2Witness`, `D368ReleaseSat`) get the parameter register
  set to `impDefX925`; the witness theorem then shows `Gb10ImpDef` and every L1 premise hold together. One
  instance per core type.

L1 statements: a group that is not yet generalised keeps its constants through one explicit premise,
`ImpDefPinned r := <conjunction of (impDefOf r).<field> = ImpDef.upstream.<field> for those fields>`, a new field of
a new `ChipPremisesV2`. This changes the premise list (Doug signs), but it adds no assumption: the model made
exactly this assumption, invisibly. Generalising a group is then a new version that drops that group's conjuncts.

## 5. FP-trap support (D387) first

Today the model fixes all eight FP-trap answers to `true`, so at L1 a scalar FP instruction can take the trapped
exception (EC 0x2C), and D387 had to weaken the ScalarFP exit claim to allow cumulative-bit changes in FPSR. Decision
387 already says L2 should remove that arm on GB10 "via IMPDEF if chip facts support". The answers involved:

| IMPDEF name | asked by | role |
|---|---|---|
| `Support trapping of floating-point exceptions` | `FPProcessException` | chooses trapped exception vs setting the cumulative bit |
| `IMPLEMENTED_trapping of {Invalid Operation, Divide by Zero, Overflow, Underflow, Inexact, Input Denormal} floating-point exceptions` | `__get_FPCR`, `__set_FPCR`, `__get_FPSCR`, `__get_FPEXC32_EL2`, `__set_FPEXC32_EL2` | whether the FPCR trap-enable bit can be set at all (else it reads as zero) |
| `IMPLEMENTED_trapping of floating-point exceptions` | `__get_FPEXC32_EL2` | AArch32 only; converted for completeness, no L1 use |

With the six per-exception answers false, the FPCR value that reaches `FPProcessException` has its enable bits
clear, so the trapped arm is dead for two independent reasons. L2 needs either one.

L1 work once the answers are parameters:
* `ScalarFP/Exception`: `signal` gets its `supported = false` branch (`SetAccumulatedFPExceptions`), a normal
  completion with one more sticky-flag write. The `true` branch is the existing proof.
* FPCR read/write sanitiser lemmas: masks become a function of the six fields (6 proof references today).
* Statements: the ScalarFP exit statement is unchanged in shape (D387's relation already covers both branches), but
  it is now proved for every answer: a new version with a witness for each value.
* L2: `gb10_fpTrappedException_unreachable`: on a state with `Gb10ImpDef`, no scalar FP instruction ends in EC 0x2C.
  That lets a later L2/L6 statement drop the cumulative-bit arm for GB10 without touching L1.

## 6. Full-path estimate

Assumes v10 is on main first. Times are my estimates; machine times are from R4/R6 measurements.

**FP-trap (model v11)**

| # | Step | Who | Time |
|---|---|---|---|
| 0 | Boss review of this doc; Doug decides section 8 | boss/Doug | - |
| 1 | Generator probe for layout A2 on a tiny Sail file | modsys or pipeline | 15 min |
| 2 | Patch 013 in `model/sources`: new `32-armcert-impdef-params.sail` (register), 8 entries of `09-impdefs.sail`; header, README, series | modsys (owner of 09-impdefs patches) | 1 h |
| 3 | Regenerate v11 (12-37 min), `check.py`, definition diff vs v10: expected only the register declarations and `ImpDefBool` | l4-fidelity / launch-1 | 1 h |
| 4 | Isla tier-2 re-run with the register pinned to the old constants; must equal the v10 run | l4-fidelity | 1-2 h machine |
| 5 | Cold rebuild of L1/L2 against v11 and repair: `ImpDef.Defs`, `ImpDef.Read`, `ImpDef.Frame`; census regenerated; scope lists gain the new location; 8 proof references move to `ImpDef.Read` | launch-1 + pipeline | 3-4 h |
| 6 | Chip fact: EL0 probe on each core type (write FPCR trap-enable bits, read back; a tiny C program run once per PE), added to the `Data.lean` generator inputs with its capture | pipeline | 1 h + Doug's yes on the new fact |
| 7 | L1: second branch of `signal`, FPCR mask lemmas, new statement version + witnesses | pipeline | 4-6 h |
| 8 | L2: `Gb10ImpDef`, unreachability theorem, witness per core type | pipeline | 2-3 h |
| 9 | Re-run `gen_table.py`; the 8 rows turn from `model-fixed` to `register` | pipeline | 5 min |

Total about 2 working days elapsed; steps 2-5 serialise on the machine, 6-8 can start against a v11 worktree as soon
as step 3 is done. Risk: step 5. Any proof that enumerates registers by `decide` over a bank, or names the write
scope of a system-register handler, sees one more location; v10 needed 45 consumer modules repaired for a
three-definition change. I count 6 files that name the C40 registers explicitly, which is the lower bound.

**All remaining groups (model v12)**

| Group (`impdef-groups.tsv`) | Answers | Model call sites | Proof refs | Generalising needs | Size |
|---|---|---|---|---|---|
| fp-trap | 8 | 32 | 8 | done in v11 | - |
| fp-other | 2 | 5 | 3 | FPSCR LEN/STRIDE mask case | S |
| id-trap (ID register traps by `HCR_EL2.TID3`, EL0 UNDEFINED choices) | 19 | 22 | 26 | both trap outcomes per handler; the handlers are generated | M |
| pmu-spe-events | 60 | 102 | 66 | per-event filter masks in PMU/SPE register handlers; generated, one schema | M |
| debug | 4 | 23 | 4 | `TDOSA` trap choices | S |
| activity-monitors | 2 | 32 | 2 | AMU counter write handlers (82 handlers, D449) | M |
| translation-memory | 25 | 34 | 52 | walk and fault choices (`FEAT_LSE2: access is atomic`, contiguous-bit fault, BBM, PoP/PoDP, IC/DC faults); each is a real second case in the memory proofs | L |
| mops | 1 | 1 | 0 | none until MOPS forms are in the inventory | S |
| security-el3-gic | 7 | 4,248 | 54 | `EL3 trap priority when SDD == '1'` is in every system-register handler; `Secure-only implementation` is in the security-state queries | L |
| aarch32 | 4 | 22 | 1 | none at L1 (no AArch32); stays pinned | - |
| ras-serror | 4 | 4 | 5 | SError edge/level and syndrome choices in the interrupt poll | M |
| mpam | 1 | 3 | 2 | label precedence | S |
| other | 8 | 19 | 5 | mixed; includes `PFAR_ELx is valid`, `vector instructions set TFV to 1` (FP trap syndrome), streaming-mode tag checking | M |
| 6 stubs (`ProcessorID`, exclusive-monitor VA tracking, LS instruction syndrome, `SupportedPowerTwoSVL`) | 6 | - | - | separate patch; not table entries | M |

Steps: (v12-1) one patch converting all 137 remaining entries, generated from `impdef-groups.tsv`, plus
`ImpDefPinned` over all of them, plus the generated `ImpDef.Read` lemmas: 1 day including regeneration, Isla and cold
rebuild, with the 220 remaining proof references rewritten mechanically to cite `ImpDef.Read` + `ImpDefPinned`.
(v12-2) GB10 answers for all fields: measurement where EL0 can observe the answer, Technical Reference Manual
otherwise: 1-2 days, and each is a chip fact for Doug. (v12-3) Generalising groups, cheapest first (S groups about
half a day each, M 1-2 days, L 3-5 days): about 2 weeks for everything except `aarch32`, which should stay pinned.
Generalising is optional per group: after v12-1 nothing is hidden any more, which is the audit's point.

## 7. Interactions

* **v10 / R6.** Patch 013 applies after 012 and touches `09-impdefs.sail` and one new file only; 012 touches
  `12-sysregs.sail`. No textual overlap. Do not start step 2 before v10 is on main: a second regeneration in flight
  would confuse the provenance chain. This design uses nothing of v10 beyond its patch list.
* **The 51 v10-sensitive G1 rows.** 34 are IMPDEF entries asked from system-register handlers (groups id-trap,
  pmu-spe-events, activity-monitors, part of security-el3-gic). Their conversion in v12 lands on proofs that R6 is
  repairing now, so v12 should start only after the v10 consumer repairs are on main, and `gen_table.py` should be
  re-run on v10 first.
* **G2.** G2's cheap rows are the four MSR `X[t]` exclusions, removable after v10. They change scope predicates,
  not the model, and are independent of G3. If G2 and the v11 statement versions are ready together, sign them in
  one batch so Doug signs once.
* **Model provenance (D-MODEL-PROVENANCE).** Each bump repeats the accepted procedure: committed patch, regeneration
  by `regen.sh`, `check.py`, Isla re-run. That fixed cost per bump is why this design has two bumps, not thirteen.
* **L6 / CertiFFI.** The IM needs the same record as a parameter of its step relation, with the chip's answer set.
  That is L6 work in CertiFFI and not part of G3; the interface in section 4 is what it would import.

## 8. Decisions needed

1. Mechanism A (configuration register), layout A2 if the probe passes. Default if no answer: A2 with A1 fallback.
2. Two bumps (v11 FP-trap only, v12 everything else) versus one bump for everything. Default: two.
3. `ImpDefPinned` as a new signed `ChipPremisesV2` field in v12 (it makes the model's hidden constants explicit).
   Doug's decision: it changes the premise list.
4. GB10 FP-trap answers as a new measured chip fact, per core type. Doug's decision: new trust.
5. Owner of patch 013: modsys wrote 001-003 on the same file; I propose modsys writes it and pipeline does L1/L2.

## 9. G1 hygiene findings (notes only, not fixed here)

* `ImpDefBool` has two entries for `"Edge-triggered SError"` (upstream `09-impdefs.sail`); the second is dead. Patch
  013 or the v12 patch should delete it, with the deviation recorded in the patch header.
* The model calls three names that `Census/ImpDef.lean` does not list: `Accessibility of registers encoded with
  op0=0b11 and CRn=0b1x11 is allowed`, and the two `No fault generated for DC operations if Po{C,U} is before any
  level of cache`. `gen_impdef.py` scans `(__IMPDEF_boolean "` only; these are called as `ImpDefBool "..."`
  directly. The fix is one more alternative in its regex, applied when the census is regenerated at v11 (step 5).
