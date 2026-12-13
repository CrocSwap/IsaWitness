# prog_respects FramesOK premise (D665, following D623e/D656): DRAFT for Doug (prepared by l4-fidelity; proof by
# runtime-arch)

Yes, it is signed: `prog_respects` is signed text in two places.
- `docs/statements/s1-summary.lean.txt:174`: the statement itself (Model/Summary/Laws, S1.4).
- `docs/statements/new-card/CardV2.lean.txt:37`: `def S1ProgRespects : Prop := type_of% @prog_respects`, the
  card's S1 field. Its text doesn't change, but its meaning follows the theorem's type, so it changes with it.

## The change (s1-summary.diff)
One premise is added, `(hfo : p.FramesOK)`, after `(hr : p.Raises ks)`. Nothing else changes.

## Why the meaning holds
- It is the same statement over the same programs. Before D656, every `Prog` value carried its frame proof in
  each `setRegs` node (`frames : ∀ s, fp.Frames (g s)`). D656 moved that field verbatim into
  `Prog.FramesOK`'s `setRegs` case. So the old `Prog` values correspond exactly to the new pairs
  `(p, hfo : p.FramesOK)`: drop or re-insert the field at every node. Old `∀ p, ... → Respects p.run τ` and new
  `∀ p, p.FramesOK → ... → Respects p.run τ` say the same thing.
- Why the proof needs it: `Respects` says registers outside `ws` are kept, and the `setRegs` case gets that
  from the frame property. Without `hfo`, the statement would be false for a non-framing `setRegs`.
- Every card program is a form program. Forms' `FormValid.framesOk : d.AllProgs (·.FramesOK)` (signed in D656)
  supplies `hfo` wherever the card or S3 uses it, so nothing downstream gains an undischarged premise.
