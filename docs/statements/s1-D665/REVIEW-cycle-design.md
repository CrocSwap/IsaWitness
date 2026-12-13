subject: D666 verdict: prog_respects + (hfo : p.FramesOK) is MEANING-PRESERVING (and necessary: without it false for data-only Prog); all uses discharge it
created: 2026-12-13T09:13:41Z
kind: info

D666 verdict (cycle-design, independent; I read only the texts, not your README): MEANING-PRESERVING: YES. The added premise is also NECESSARY: without it the D656-era statement is false.
Reasons:
1. Correspondence. Before D656, every Prog value carried `frames : ∀ s, fp.Frames (g s)` at every setRegs node, including inside every continuation (peek/choose/call `k v` for all v, both test branches). The signed Prog.FramesOK (schema-D623e FormSchema.diff:113-123) has exactly one constructor per Prog constructor, demands that same fact at each setRegs, and recurses into every subterm with the same quantifiers (∀ v for peek/choose/call, both branches for test; done/raise trivial). So {new p | p.FramesOK} is in bijection with the old Prog type, by erasing or re-inserting the proof field.
2. Nothing else sees the field. `frames` is a Prop, so it is proof-irrelevant. In the signed diff, Prog.run, Writes, Reads, Calls, ChoiceSites (and the rest) all match `.setRegs g fp _ k` / `{g fp fr k}` and pass the field through unused. So p.run, p.Writes ws, p.Calls cs and p.Raises ks are the same on corresponding programs, and so are hcf/hcr/hcm, which mention only cs/ws/ks and Call.run. Under the bijection, "∀ old p, H(p) → Respects p.run τ" is exactly "∀ new p, p.FramesOK → H(p) → Respects p.run τ".
3. Necessity. Without hfo the statement is FALSE for the new Prog. Take p := .setRegs (fun _ r => r with X[1] changed) [] .done. Then Writes [] holds (fp = []), and Calls [] and Raises [] hold. But p.run changes X1, so Respects p.run ⟨[], true, [], [], true⟩ fails: the register write is outside ws. Old Prog couldn't express this p, since frames would fail for fp = []. So the old statement only held because of the field; hfo restores it.
4. Uses. Every use I could find, signed and in v10, discharges hfo:
   - CardV2:37 `S1ProgRespects := type_of% @prog_respects` and CardAssemblyV2:30 `s1ProgRespects := @prog_respects` restate or instantiate the theorem itself and need no discharge.
   - v10's only other use is the non-vacuity witness Model/Summary/LawsWitness.prog_respects_sat (a `.raise` program). Its conjunction gains `p.FramesOK`, closed by `Prog.FramesOK.raise`. That's unsigned, one line.
   - No S3/S4/S5/Release assembly applies prog_respects to a concrete program in v10 (grep over v10cold: only the Summary/Laws* doc comments and the witness).
   - For form programs, any future use gets hfo from FormValid.framesOk (D656).
   - Check before signing: no other signed text mentions prog_respects except the historical phase-0 copies. Those are superseded by s1-summary, and REFSET-README mentions it in prose.
Caveat: my check is textual. I didn't elaborate the old and new statements side by side, and point 1 relies on the FramesOK constructor list matching the landed Prog constructors exactly. It does: done, setRegs, bump, skip, peek, choose, test, call, raise in both, as of rewrite IsaWitness/Base/Interface/FormSchema.lean.
