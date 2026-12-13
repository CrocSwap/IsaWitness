# Prog data-only re-sign package (D623 route e, D651): DRAFT for Doug (prepared by l4-fidelity; code by lane-c,
# cycle-design and modsys)

Why: C7 allows only rfl theorems in foundational ([F]) code. The signed Base schema's `Prog.setRegs` carries a
proof field, `(frames : ∀ s, fp.Frames (g s))`. So every program value is proof-carrying, and every definition
that builds one contains proofs, which C7 forbids in [F]. Doug chose route (e) (D651): `Prog` becomes data only,
and the frame property becomes a separate Prop that each form proves.

## What changes in signed or pinned text
1. Pinned `Base/Schema/Defs` (rewrite: IsaWitness.Base.Interface.FormSchema; `FormSchema.diff`, from lane-c's
   base/lanec c642a40, the D643-signed state, to 0947891):
   - `Prog.setRegs (g) (fp) (frames : ∀ s, fp.Frames (g s)) (k)` becomes `Prog.setRegs (g) (fp) (k)`.
   - NEW `inductive Prog.FramesOK : Prog → Prop`. It has one constructor per `Prog` constructor, in the same
     style as `Prog.Safe`. Its `setRegs` case requires exactly the old field, `∀ s, fp.Frames (g s)`.
   - The binders and patterns of `Prog.Reads/Writes/Calls/ChoiceSites/NoRaise/Raises/Safe` and `Prog.run` drop
     the frames argument (`{g fp fr k}` becomes `{g fp k}`; 9 sites).
   - Two doc lines (the Frames bullet, and `Prog.Reads`' "by `frames`") now name `Prog.FramesOK`.
2. Signed `vocabulary.lean.txt:833`, `Prog.CallArgs`: the pattern `| G, .setRegs g _ _ k =>` becomes
   `| G, .setRegs g _ k =>`. The right-hand side is unchanged (cycle-design f3a8eed; Base FormValid, the same
   line).
3. NEW field `FormValid.framesOk : d.AllProgs (·.FramesOK)` (`FormValid.diff`), next to the D611 NEW fields.
Not signed text: Cycle's `Prog.ViewQuietTS` pattern (D611 draft text, in no signed set) gets the same one-token
pattern change.

## Why the meaning is kept
- Every program the signed statements are about is a program of `fullInventory`, i.e. of a Forms form. The
  signed S3 texts are stated at `fullInventory`. The thin `S3ClassifiedV2G canon` is used only at
  `canon := fullInventory` (`v2_signed_of_generic`, `S3CardV2 := ∃ canon, ...` with witness `fullInventory`).
  For those programs, `FramesOK` is proved per form in Forms (field `framesOk` of the `FormValid` instance that
  `Forms.Export` provides), so the frame property still holds of every such program. It is now a theorem, not a
  constructor argument.
- No signed statement quantifies over an arbitrary `Prog` and uses its frames. The frame readers (v10 RunOK2,
  S3CensusFp, and others; about 10) are private proof code in Cycle, which takes `FramesOK` from
  `FormValid.framesOk` (cycle-design H4).
- `Prog.FramesOK`'s `setRegs` premise is the removed field verbatim, so `p.FramesOK` holds exactly when `p` could
  have been built with the old constructor.

## The proof-carrying definitions (informational: none is signed text)
Source: modsys, 08:20Z, from a grep of `.setRegs` (the `Prog` constructor) in runtime-arch arch/mi-p 90768a7e939.
Seven definitions build `setRegs` nodes with a frame proof today. After (e), each moves to Core [F] ModelDefs as
data only, and its frame fact becomes a ModelFacts field, proved in Core.P from v10's unchanged `*_frames` lemma;
those fields discharge `FormValid.framesOk`.
| v10 def (module) | v10 frame lemma | fact after (e) |
|---|---|---|
| Kit.GprResult.prog (Kit/GprResult) | frames | `∀ draws dst value, Prog.FramesOK (prog draws dst value)` |
| Kit.SimdReg.storeWith (Kit/SimdReg) | updateZ_frames | `∀ i value vlen, Prog.FramesOK (storeWith i value vlen)` |
| Kit.LdstKit.setX (Kit/LoadStore/Single) | x_frames | `∀ d v k, Prog.FramesOK k → Prog.FramesOK (setX d v k)` |
| Kit.LdstKit.setSP (Kit/LoadStore/Single) | sp_frames | `∀ v k, Prog.FramesOK k → Prog.FramesOK (setSP v k)` |
| Kit.LdstKit.speTail (Kit/LoadStore/Single) | spe_frames | `Prog.FramesOK speTail` |
| Kit.LdstKit.speSIMDFPTail (Kit/LoadStore/SIMDFP) | speSIMDFP_frames | `Prog.FramesOK speSIMDFPTail` |
| Std.BtiStep.decodePrefix (Model/BtiStep) | see_frames | `∀ see ks p, Prog.FramesOK p → Prog.FramesOK (decodePrefix see ks p)` |

Three more were held only because they import one of these: Kit.EodCases.spec, Kit.FeatureProgram.wrap (whose
`.setRegs` is a `Prog.Reads` case, not a `Prog` node), and Std.BtiStep.spec (with Kit.RangedBtiStep.spec). They
carry no frame proof and move unchanged; their FramesOK follows from the seven by `Prog.FramesOK`'s
constructors. None of the ten is signed or pinned text.

## Evidence
- base/lanec 0947891: all Base modules compile with 0 errors (lane-c, A725 core 13; FormSchema 1.89 s).
- cycle/phaseB f3a8eed: Cycle [F] compiles against it (cycle-design).
- Base on rewrite (5f405c8e9d4) is the D643-signed state. This package lands on top after the signature.
