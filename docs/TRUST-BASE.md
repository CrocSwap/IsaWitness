# IsaWitness trust base

Lean checks proofs against the definitions and hypotheses in the imported modules.
Applying a result to hardware also depends on the accuracy of the model, the chip
data and the premises of the specific theorem. Source hashes establish which
definitions were used. They cannot establish agreement with hardware.

## Proof checking

The repository pins Lean 4.35.0 in [lean-toolchain](../lean-toolchain).
Checking a proof relies on the Lean kernel and the toolchain used to run it.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Consult the Lean statements for the premises required by a particular claim.

## Model v10

[REVISION.json](../model/REVISION.json) identifies 1,569 ArmFull modules and
11 Sail runtime modules. It records hashes for the canonical sources and the
regeneration inputs. Its `proof_commit` is null. Use the repository revision
containing the proof to identify the precise proof and model pair.

| Component | Source and local changes |
| --- | --- |
| Arm architecture model | [Upstream inventory](../model/sources/UPSTREAM.json) identifies 22 files from sail-arm `7d058164` (Arm v9.4-A) and ten local inputs. The [patch series](../model/sources/patches/series) includes [patch 012](../model/sources/patches/012-msr-xt-restore.patch). |
| Lean generator | Sail `3df54034` with the [local backend patch](../model/sources/generator/0001-armcert-lean-backend.patch). The [generation script](../model/sources/regen.sh) specifies the invocation and applies the module, syntax and performance post-passes in order. |
| Sail runtime | [Upstream identity](../vendor/lean-sail/UPSTREAM.json) pins lean-sail `c816ea7a`. [Setup](../tools/fetch-lean-sail.py) checks the input hashes and applies [coordinate edits](../vendor/lean-sail/edits.json) to reconstruct eight files in both the raw and build trees. Each tree also tracks BitVec, AbstractReal and AbstractRealRat. Setup checks all eleven files in each tree. |

Model v10 changed `AArch64_SysRegRead` and `AArch64_SysRegWrite` and added
`AArch64_AutoGen_SysRegWriteRestoringXt`. The read restores Xt before raising
an undefined instruction exception for an unavailable event counter. The new
helper restores Xt if the write handler throws. The write updates the clock
divider only after the handler returns.

The v0.18 tag (`39c82dede`) includes the eight runtime files in each tree.
Later revisions reconstruct those files during setup as described above.
A normal build uses the generated Lean checked into the repository and the
verified runtime. Reproducing the translation separately requires the
[generator environment and instructions](../model/sources/README.md).
The translation, local patches and post-passes all matter when interpreting
the Lean definitions as a model of the architecture.

## Scope of the evidence

### Clean regeneration

[The comparison script](../model/sources/check.py) checks regenerated Lean
sources against the canonical hashes. The [v10 acceptance record](../model/sources/ACCEPTANCE.json)
allows no differences. The nested v9 exception for generated comments applies
only to v9. The v0.18 tag recorded no clean regeneration run for v10.
This check tests whether the generator reproduces the sources. It does
not test the model against hardware.

On 22 December 2026, regeneration from a clean checkout of `feb6dced7`
using a cached set of Z3 results reproduced all 1,580 canonical files byte
for byte. No files were missing or extra.

### Translation from Sail to Lean

The [Isla comparison](../tools/isla-tier2/README.md) checks the translation
by comparing Isla’s symbolic execution of the Sail source with execution of
the translated Lean model, one instruction at a time. Profiles A and B use
different initial states.

The [v9 results](../evidence/isla-tier2/RECEIPT.json) cover 3,855 cases per
profile (771 instruction forms with five inputs each). Each profile had zero
mismatches. Of the 51 cases without a direct match, follow-up checks settled
50 under the conditions tested. For 20 of those cases the Lean check sampled
three values for an architecturally unknown fault address. The remaining case,
`477.ones`, exceeded Isla’s signed 128-bit integer range during a multiply-add.

The [v10 comparison](../evidence/isla-tier2/v10/RECEIPT.json) used a separate
executable copy of the Lean model. Each profile again had 3,855 cases and
zero mismatches. Profile A had 2,262 ordinary matches and 1,542 matching
exceptions. Profile B had 2,263 and 1,541 respectively.

Of the other 51 cases per profile, a solver settled 20 symbolic results,
all eight choices agreed in 10 cases with multiple paths, and 20 fault
addresses agreed at the three sampled values. Only `477.ones` remained
unresolved. Isla stopped at the same integer limit. The six main result
files for each profile were byte-identical to their v9 counterparts.

The intermediate Isla file used for this comparison had a different hash
from the one recorded for an earlier v10 build whose file was not kept,
and a repeat build differed from this run only in directory names and
numbered identifiers. The earlier hash difference remains unexplained.

### Hardware comparison

A separate replay compared an executable copy of model v10 with a trace
recorded on GB10. Under the recorded comparison rules, 13,713,443 of
13,766,240 steps matched, including 5,645 with pointer authentication keys
renamed. The comparison excluded some atomic operations, environment
interactions and unobserved state.

These checks cover the cases tested. They do not prove correspondence with
the Arm specification or hardware. [Historical documents](historical/README.md)
describe earlier versions.
