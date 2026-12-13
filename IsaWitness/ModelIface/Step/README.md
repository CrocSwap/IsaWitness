# IsaWitness.ModelIface.Step

Namespace `modeliface-step` (model-interface), owner l6-2. The UserView proofs that need the model (D612): the
port of v10's signed-root cones (D621), 1,252 modules. UserView keeps only its [F] statements and Export.

- `PORTMAP.tsv` lists every ported module: the v10 module, its Step module, owner, porting method, and v10 R6-s.
  Path rule: `IsaWitness.Std.UserView.X` becomes `IsaWitness.ModelIface.Step.X`, and `IsaWitness.Std.Kit.X` becomes
  `IsaWitness.ModelIface.Step.Kit.X`. Namespaces inside modules stay as in v10.
- Owners: `surge-program-a` owns the 382 row/propGen modules (D691) plus `Step.Projection.Internal.RowReplay`.
  l6-2 owns everything else. Nobody edits a module they don't own.
- Methods (measured, see ~/fleet/sprint/rewrite/userview-F.md "Step build recipe"):
  - `replay_named`: Core.Tools.Replay by-name scripts with checked-in `#replay_table`s. The record run is a port step;
    the tables land as ordinary source (D713: no GENERATORS rows for port output).
  - `frame: shared-root dedup + alias` (D677): each eventsObs callee root is proved once and cited via
    `isawitness.sourceFrame.projectionFacts`.
  - `frame: FrameFacts citation` (D664): `preserves_of_agree` / `successPreserves_of_agree` from
    `Summary.Interface.FrameFacts`.
  - `frame: generator unchanged`, and `port`: carried over as-is, with D617 ModelFacts shims and the D652 BitClosed
    threading where it applies.
- Facts from the model side come from ModelFacts classes (D617) and Core.Tools helpers; Arch and Cycle modules are not
  imported.
