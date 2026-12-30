# The Sail runtime

The generated Arm model in `model/ArmFull` imports these nine files. They define bit vectors, integer ranges, the state, the monad and the
log of events that the model is written in.

| Files | Where they come from |
| --- | --- |
| `Sail.lean`, `Sail/Attr.lean`, `Sail/Common.lean`, `Sail/ConcurrencyInterfaceV1.lean`, `Sail/IntRange.lean`, `Sail/Sail.lean` | [rems-project/sail](https://github.com/rems-project/sail) at `446fb477`, folder `src/sail_lean_backend/Sail`, under the [BSD 2-Clause license](LICENSE). The folder there is divided differently: most declarations come from its `Sail.lean`. We changed them and added to them. |
| `Sail/BitVec.lean` | the same folder, under Apache-2.0, copyright Amazon.com, Inc. or its affiliates. The notice stands in the file, the text of the license in [THIRD-PARTY-NOTICES.md](../../THIRD-PARTY-NOTICES.md#mathlib-license). We kept one declaration. |
| `Sail/AbstractReal.lean`, `Sail/AbstractRealRat.lean` | part of this project, Apache-2.0; not found in Sail 446fb477 or lean-sail c816ea7a |

[`PROVENANCE.tsv`](PROVENANCE.tsv) says for each declaration in the first six files whether it was copied or changed, or is part of this project.

Up to v0.31 the runtime came from another repository, `rems-project/lean-sail`. Nothing here is fetched from it any more.
