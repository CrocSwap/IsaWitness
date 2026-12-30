# ModelIface G generator (D578)

G proves, for every monadic model function `f` in its scope, that `f` stays within its generated summary:

    okL.f : ∀ (L : FLaws), ∀ xs, Respects sig.f (f xs)

`FLaws` is ModelIface F's statement of the per-operation laws; P proves it, and Release instantiates `L` with
the value exported by `IsaWitness.ModelIface.Export`. G never imports P, so the two build in parallel.

## Pieces

| path | what |
|---|---|
| `IsaWitness/ModelIface/Summary/Frame/Kit.lean` | generic program-step tactics (`ev_*`, join points) |
| `IsaWitness/ModelIface/Summary/Frame/Rules.lean` | the rule lemmas the scripts cite, derived from `L : FLaws` |
| `tools/modeliface_g/gen_frame.py` | pure-Python generator: with `--all`, modules from `inputs/modeliface_g/frame.tsv` |
| `inputs/modeliface_g/frame.tsv` | per function, callee-first: callees, rule-index script, recorded replay ms |

## Only up to v0.31: the recorder and its engine

`Summary/Frame/Sig.lean` (the summarizer), `Summary/Frame/Lib.lean` (the engine) and `tools/modeliface_g/record.py` (the recorder) are
no longer in the tree. The recorded data in `inputs/modeliface_g` stays, and `Summary/GicMono` is made from it.
The modules that `gen_frame.py --all` and `gen_data.py --all` write need the engine, so they compile only with v0.31.
Whoever records again does it in a tree of v0.31: nobody has tried the three files with the runtime of this version.
Everything below on compiling these modules, on recording and on the gate before new inputs describes that version.

## Generated modules

Of the modules made from these inputs, the library uses only `Summary/GicMono` (`gen_gic_mono.py`, from `frame.tsv`). The
modules below are not in the tree. Their generators and inputs are: `--all` writes them, a run without it does not. The build therefore does not check
`sigs.tsv`, `lists.tsv` and the scripts in `frame.tsv`. After a change of the inputs, write the modules and compile them in a tree of v0.31 (see above).

- `G/Data/Sig<nn>`: `def sig.f : FnSummary := g_sig% f` (computed from the body and the callees' summaries,
  exposed) and `theorem wf.f : sig.f.WF := ⟨rfl, rfl⟩`.
- `G/Frame/Ok<nn>`: `theorem ok.f (L : FLaws) (h_i : g_resp% c_i) … : g_resp% f`, proved by replaying the
  literal script: one recorded rule index per goal, depth-first, never a search. Callees are hypotheses
  (assume-guarantee), so the Ok modules are independent of each other and build in parallel.
- `G/Frame/Link`: `theorem okL.f (L : FLaws) : g_resp% f := ok.f L (okL.c_1 L) …`, callee-first.

## Regenerating

    python3 tools/modeliface_g/gen_data.py --all           # the summaries, which the frame modules import
    python3 tools/modeliface_g/gen_frame.py --all          # the frame modules (both under $RW_GEN_OUT if set)
    python3 tools/modeliface_g/gen_frame.py --all --rows   # the GENERATORS.tsv rows

## Recording (after a model or engine change)

    G_LP=<model oleans> G_TREE=<tree with build/> G_WORK=<scratch> \
      python3 tools/modeliface_g/record.py order <roots file>
    ... record.py sigs --cores <core>
    ... record.py rec --cores <cores>

`rec` writes `inputs/modeliface_g/frame.tsv`; a function the search cannot close keeps an empty script (its
summary only, no `ok`/`okL`) and is listed in `<work>/fails.txt`.

## G-data: summary literals (surge-stageb, D597)

`tools/modeliface_g/gen_data.py` is pure Python. With `--all` it emits the summary data from the committed inputs:

| path | what |
|---|---|
| `inputs/modeliface_g/lists.tsv` | every distinct `Loc` list once: id, parent (the longest listed prefix), the remaining elements |
| `inputs/modeliface_g/sigs.tsv` | per function: writes id, reads id, elChange, raises, calls, mayFail, choice |
| `Summary/Data/Sig/M<nnnn>` | `locs.L<k> := List.append locs.<parent> [..]`, `sig.F := FnSummary.mk ..`, `wf.F := ⟨rfl, rfl⟩` |
| `Summary/Data/Sigs` | umbrella: every Data module plus `Summary.Frame.Lib`, which is what the Ok modules import |

The Data modules import `Interface.Summary`, which pulls in only `ArmFull.Defs` and `SpecializationV1`, plus each other for shared lists. They never import the full model, so they build in parallel with it.

Packing is done by `tools/buildtools/pack.py` with the `G.sig` cost family. That family is calibrated on 80 A725 module builds on cores 2-4: leave-one-out error 6%, q_upper 2.12.

Lists are joined with `List.append`, not `++`. The `binop%` elaborator took 37 s on a 400-element chunked literal, against 0.3 s for one plain literal.

Recording happens after a model or engine change, not at land. First build the `g_sig%` chain (`record.py order`, then `record.py sigs`). Then dump it and compress it into the inputs:

    sed s/@LAST@/<last chain Sig module>/ tools/modeliface_g/dump_sigs.lean.in > Dump.lean
    G_ORDER=<order.txt> G_DUMP_OUT=dump.tsv LEAN_PATH=<model>:<chain build> lean -j1 Dump.lean
    python3 tools/modeliface_g/record_data.py dump.tsv --diff
    python3 tools/modeliface_g/gen_data.py --all

Gate before committing new inputs: every emitted `sig.F` must equal its `g_sig%` value by `rfl`. To check:
1. Generate a copy with `--all` under another namespace (`G_DATA_NS`, `G_DATA_PREFIX`, `G_DATA_UMBRELLA`).
2. Against the chain oleans, check `example : <chain>.sig.F = <copy>.sig.F := rfl` for every function.

Last run, 2026-12-13: 11751 of 11751 pass, 549 X925 core-s.

### Masks (numeral form)

The `wmask`/`rmask` fields hold `locs.mL<k>`, a number built from the bit list by `mask% [k, ..]`
(`Summary/Data/Mask`, an elaborator that writes one raw numeral). A child list's mask is
`Nat.lor locs.m<parent> (mask% [rest])`. The kernel can then compare masks in an `LeB` decide without
recomputing `maskOf` over the list, which burn-5 measured as 25x cheaper per decide. Every mask is tied to its list by
`theorem locs.wL<k> : locs.mL<k> = maskOf locs.L<k> := by decide +kernel`, and `wf.F := ⟨locs.wW, locs.wR⟩`.
`Loc.bit` reaches 90119, so writing the masks out as decimal numerals would be about 65 MB of source.

Recording needs the bit of every list element:
1. Fill `tools/modeliface_g/loc_bits.lean.in` with the elements, then run it to get `bits.txt`.
2. Paste the elements and the bits into `BITS.tsv` (element TAB bit).
3. Run `record_data.py dump.tsv --bits BITS.tsv`. It refuses an element that has no bit.

The rfl gate now compares the chain's `sig.F` with `FnSummary.mk` of the copy's fields, with the masks recomputed by `maskOf`.
Last run, 2026-12-13: 11751 of 11751 pass, 525 X925 core-s.
Measured on A725 cores 2-4: 126 modules, 494 core-s total, max module 11.0 s. `G.sig` family: n=129, q_upper 1.66.
