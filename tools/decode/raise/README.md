# S7c decoder coverage generators

These scripts generate `IsaWitness/ModelIface/Decode/Raise/`, the proof of `s7_decoder_coverage_stmt`
(`Raise.Coverage.s7_decoder_coverage`, exported as `Export.S7.decoderCoverage`). From the repo root:

    D=tools/decode/raise; O=/tmp/raise-out
    python3 $D/gen_raise.py . $O 80     # Kit.lean, R00..R24.lean, raise-rows.tsv (keep $D/raise-rows.tsv in step)
    python3 $D/gen_arms.py . $O         # Arms/<Family>/<Seg>.lean, arms.tsv, special.tsv
    python3 $D/gen_special.py . $O      # Special.lean (SEE-cube and covered-cube clauses)
    python3 $D/gen_hand.py . $O         # SpecialHand.lean (clauses 26, 990, 1179, 275)
    python3 $D/gen_groups.py . $O       # Groups.lean, Top.lean

`Pattern.lean`, `First.lean`, `Ctx.lean` and `Coverage.lean` are hand-written. `real.txt` lists the
decode functions that take the `real` type parameter only through their callees (found by trial
compile). `kit_tmpl.lean` is the body of `Kit.lean`.
