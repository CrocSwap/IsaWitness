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
| Arm architecture model | [Upstream inventory](../model/sources/UPSTREAM.json) identifies 22 files from sail-arm `7d058164` (Arm v9.4-A) and ten local inputs. The [patch series](../model/sources/patches/series) includes the v10 change to system register accesses and Xt restoration in patch 012. |
| Lean generator | Sail `3df54034` with the [local backend patch](../model/sources/generator/0001-armcert-lean-backend.patch). The [generation script](../model/sources/regen.sh) specifies the invocation and applies the module, syntax and performance post-passes in order. |
| Sail runtime | [Upstream identity](../vendor/lean-sail/UPSTREAM.json) pins lean-sail `c816ea7a`. [Setup](../tools/fetch-lean-sail.py) checks the input hashes and applies [coordinate edits](../vendor/lean-sail/edits.json) to reconstruct eight files in both the raw and build trees. Each tree also tracks BitVec, AbstractReal and AbstractRealRat. Setup checks all eleven files in each tree. |

A normal build uses the generated Lean checked into the repository and the
verified runtime. Reproducing the translation separately requires the
[generator environment and instructions](../model/sources/README.md).
The translation, local patches and post-passes all matter when interpreting
the Lean definitions as a model of the architecture.

## Scope of the evidence

The [v10 acceptance record](../model/sources/ACCEPTANCE.json) lists no allowed
differences. [The comparison script](../model/sources/check.py) checks regenerated
output against the canonical hashes. The v10 record has no recorded runs.
The nested v9 record documents a historical exception for differences in
generated comments. That exception does not apply to v10.

The [Isla comparison](../evidence/isla-tier2/RECEIPT.json) used the v9 Lean
model and profiles A and B. It records partial cases alongside matches.
It provides no v10 comparison or proof of correspondence with the Arm
specification. [Historical documents](historical/README.md) describe earlier
versions.
