"""Build CycleDraft/L2Sat.lean: S3RunHypsV2 (= S3HypFullG fields minus `ready`, verbatim), SatChoices/SatValid,
and the generic satisfiability and negative-control statements (D601/D604)."""
import re, sys
hyp = open(sys.argv[1]).read()
i = hyp.index("structure S3HypG"); j = hyp.index("/-- The S3 hypotheses with data-memory backing")
body = hyp[i:j].rstrip()
head, fields = body.split(" where\n", 1)
lines = fields.split("\n")
out, skip = [], False
for l in lines:
    if re.match(r"^  ready :", l): continue
    out.append(l)
fields = "\n".join(out)
head = head.replace("structure S3HypG (canon inv : InventoryWitnesses)", "structure S3RunHypsV2 (canon inv : InventoryWitnesses)")
srh = ("/-- NEW (D601): the S3 V2 hypotheses other than `ready` (the chip-determined `UserReadyCycle`): the fields of\n"
       "`S3HypFullG`, verbatim, without `ready`. Replaces the signed L2 `S3RunHyps` (which mirrored V1). -/\n"
       + head + " where\n" + fields + "\n  hdataBacked : Cycle.DataMemoryBacked s\n")
pre = open(sys.argv[2]).read()
open(sys.argv[3], "w").write(pre.replace("@@S3RUNHYPSV2@@", srh))
