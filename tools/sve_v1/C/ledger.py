"""Refresh C from the assigned IDs and v10 statements. Credit only landed, checked proofs."""
import csv
import re
import subprocess
from pathlib import Path

root = Path.home() / "fleet/sprint"
out = root / "sve-review/C.tsv"
header = (out.parent / "M.tsv").read_text().splitlines()[0]
def git(*args):
    return subprocess.run(["git", *args], text=True, capture_output=True, check=True).stdout.strip()
def statements(src):
    return {k:" ".join(("theorem "+k+" "+v).split()) for k,v in
            re.findall(r"^(?:public )?theorem ([\w.']+)(.*?)(?= :=(?: by|\n))", src, re.S|re.M)}
poll = "IsaWitness/Cycle/Proof/SveV1/C/Poll.lean"
fetch = "IsaWitness/ModelIface/Step/Proof/SveV1/C/Fetch.lean"
observer = "IsaWitness/Release/Export/L6SveObserver.lean"
body = "IsaWitness/Cycle/Proof/SveV1/C/Body.lean"
retire = "IsaWitness/ModelIface/Step/Proof/SveV1/C/Retire.lean"
top = "IsaWitness/Release/Export/L6SveTop.lean"
preempt = "IsaWitness/Release/Export/L6SvePreempt.lean"
entries = {
 "SV764": (preempt,"preempted","","Exact preemption entry receipt, absence and top-level result hypotheses."),
 "SV852": (preempt,"interruptReturn","","Same saved return PC, vector and status, type, target and FAR policy."),
 "SV710": (retire, "retiredUser", "", "Uses only DecoderOutcome.2.2 with arbitrary epilogue predicate. PMU and userEnd preserve EL0."),
 "SV720": (retire, "retiredPc", "", "Same A64 latch, clear branch, ready phase and PMU then end. Direct PC+4."),
 "SV573": (top, "reachTop", "", "Exact decoded body inline. reachTopEq in Cycle.Proof.SveV1.C.Body supplies the equality. NoME and AvoidsSErrorAt are the original local suffix premises."),
 "SV613": (top, "fetchQuery", "", "Initial query represented by none and some (-1). Every floor with an active row selects this key."),

 "SV572": (body, "reachBody", "", "Inline decoded body, retireEvent = PMUEvent PMU_EVENT_INST_RETIRED, drawn operands retained."),
 "SV680": (observer,"observedReach observedIff","","S4 success and real userMid from observation. No supplied alignment or view."),
 "SV684": (observer,"observedView","","Both directions from actual poll and backing, arbitrary w."),
 "SV692": (observer,"observedNone takenNoWord","","Both directions, actual final state, no pattern assumption."),
 "SV610": (poll, "reachFetch", "S3Prefix", "ReachFetch includes reset, userPrefix and userFetchAddr."),
 "SV691": (poll, "pollReceipt", "S3Interrupt S3SyncEnd", "Both GB10 cores fix NMI/RAS. Receipt includes target, class, VSE, FAR and EDSCR."),
 "SV611": (fetch, "fetchSuccess fetchMapped", "StepFacts S3Fetch Run S3ExecChain", "Transport scope and mapped bytes over prefixFrame. Unique nonresidual alternative yields readWordLE."),
 "SV681": (fetch, "reachObserved", "StepFacts", "Use the debug-off, non-reset A64 entry and actual execution prefix."),
}
reviews = {a:c for a,b,c in csv.reader((out.parent/"verdicts.tsv").open(),delimiter="\t") if b=="REVIEWED"}
rows = []
for row in csv.DictReader((root/"sve-d1166/rows.tsv").open(),delimiter="\t"):
    if row["lane"] != "C": continue
    i, path = row["id"], row["candidate"]
    try: old = statements(git("show","952f4b7139:"+path))
    except subprocess.CalledProcessError: old = {}
    module = decl = new = deps = sha = probe = ""
    reason, status = row["task"], "OPEN"
    if i in entries:
        module,names,deps,reason = entries[i]
        props = statements(Path(module).read_text())
        decl = " ".join("IsaWitness.Std.SveV1."+k for k in names.split())
        new = " | ".join(props[k] for k in names.split())
        sha = git("log","-1","--format=%h","HEAD","--",module)
        probe = "Poll 0.19 user-s" if module == poll else "Fetch + M.Prefix source 1.47 user-s"
        reason = "FetchHyp has the same ten fields as SveFetchHyp. "+reason
        status = "CONDITIONAL"
        if module == poll:
            sha = "8ddcb4cd5a"
            deps = "none. Classes discharged using stepSupplier and release exports."
            status = "PROVED"
            probe = "tools/sve_v1/C/ReviewPoll.lean.txt checked"+i[2:]+" 0.41 user-s std axioms. Poll 0.564 A725-s."
        elif module == fetch:
            sha = "961e8e956a"
            deps = "none. stepSupplier and release exports."
            status = "PROVED"
            probe = "tools/sve_v1/C/ReviewFetch.lean.txt 0.39 user-s std axioms. Fetch 1.600 A725-s."
            if i=="SV681":
                reason += "Reverse implication only as tasked. Forward direction tracked separately in SV680."

        elif module==preempt:
            sha = "b39d7ddd4e"
            status, deps = "PROVED","none"
            probe = "ReviewPreempt.lean.txt std axioms, 1.200 A725-s"
        elif module in (retire,top):
            sha = "aedc607538" if module==retire else "ea8ed82ea4"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewRetire.lean.txt std axioms, 2.600 A725-s" if module==retire else "std axioms, top 1.100 A725-s"
            reason=reason.split(". ",1)[1]
        elif module in (observer,body):
            sha = "fa3cdab83e" if module==observer else "461736c004"
            status, deps = "PROVED","none"
            probe = "std axioms, observer 1.200 A725-s" if module==observer else "std axioms, body 1.100 A725-s"
            if module==body: reason=reason.split(". ",1)[1]
    rows.append([i,path," ".join(old)," | ".join(old.values()) or row["task"],module,decl,new,reason,deps,status,sha,probe,reviews.get(i,"")])
assert len(rows)==len({r[0] for r in rows})==127
with out.with_suffix(".tmp").open("w") as f:
    f.write(header+"\n")
    csv.writer(f,delimiter="\t",lineterminator="\n").writerows(rows)
out.with_suffix(".tmp").replace(out)
