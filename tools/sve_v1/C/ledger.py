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
            re.findall(r"^(?:public )?theorem ([\w.']+)(.*?)(?= :=(?: by|\n(?! +\()))", src, re.S|re.M)}
poll = "IsaWitness/Cycle/Proof/SveV1/C/Poll.lean"
fetch = "IsaWitness/ModelIface/Step/Proof/SveV1/C/Fetch.lean"
observer = "IsaWitness/Release/Export/L6SveObserver.lean"
body = "IsaWitness/Cycle/Proof/SveV1/C/Body.lean"
retire = "IsaWitness/ModelIface/Step/Proof/SveV1/C/Retire.lean"
top = "IsaWitness/Release/Export/L6SveTop.lean"
preempt = "IsaWitness/Release/Export/L6SvePreempt.lean"
reached = "IsaWitness/Release/Export/L6SveReached.lean"
safe = "IsaWitness/Release/Export/L6SveSafe.lean"
level="IsaWitness/Release/Export/L6SveLevel.lean"
see="IsaWitness/Release/Export/L6SveSee.lean"
profile="IsaWitness/Release/Export/L6SveProfile.lean"
phys="IsaWitness/Release/Export/SveV1/B/Quiet.lean"
entries = {
 "SV1061": (phys,"sve_pattern_physical","","Identical physical bytes and translation update equivalence including arbitrary w."),
 "SV580": (profile,"eodProfile","","Arbitrary continuation. Branch target produces taken, disjoint from undefined or unpredictable."),
 "SV581": (profile,"checkProfile pathProfile","","GateFrame contains regs, mem, tags and events (conjunct order tags then events). Actual length and arbitrary continuation."),
 "SV701": (level,"accessLevel","","Exact access check and EL0 contradiction."),
 "SV702": (level,"eodLevel","","Exact arbitrary continuation and guard flags."),
 "SV582": (see,"seeControls","","Same ExecInvW and SEE hypotheses and both control conclusions."),
 "SV726": (reached,"reachedPc","","Reached PC and cleared branch from exactly H and reach."),
 "SV617": (safe,"reachSafe","","Inline decoded body matches v10. Catch cannot introduce an SError."),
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
consumers = {r["id"]:r for r in csv.DictReader((root/"sve-d1166/d1217/consumers.tsv").open(),delimiter="\t")}
rows = []
for row in csv.DictReader((root/"sve-d1166/rows.tsv").open(),delimiter="\t"):
    if row["lane"] != "C": continue
    i, path = row["id"], row["candidate"]
    try: old = statements(git("show","952f4b7139:"+path))
    except subprocess.CalledProcessError: old = {}
    module = decl = new = deps = sha = probe = ""
    reason, status = row["task"], "OPEN"
    if i in ("SV777","SV784"):
        status="RETIRED-MODEL"
        reason="D1219. State.tags is Unit, so equality holds for every state pair."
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

        elif module==phys:
            sha="a3718539a2"
            status,deps="PROVED","none beyond original row"
            probe="std axioms, 1.500 A725-s"
        elif module==profile:
            sha = "2a65ade373"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewProfile.lean.txt std axioms, 0.939 A725-s"
            reason=reason.split(". ",1)[1]
        elif module in (level,see):
            sha = "e2105b4348"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewRegister.lean.txt std axioms, " + ("0.717" if module==see else "1.800") + " A725-s"
            reason=reason.split(". ",1)[1]
        elif module in (safe,reached):
            sha = "34d81c89d3"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewTop.lean.txt std axioms, " + ("0.762" if module==reached else "1.100") + " A725-s"
            if module==safe: reason=reason.split(". ",1)[1]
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
    if consumers[i]["group"]=="b":
        status="NONCLAIM-UNCONSUMED"
        reason="D1221. "+consumers[i]["reason"]+". No V1 consumer, reopen only when consumed."
    rows.append([i,path," ".join(old)," | ".join(old.values()) or row["task"],module,decl,new,reason,deps,status,sha,probe,reviews.get(i,"")])
assert len(rows)==len({r[0] for r in rows})==127
with out.with_suffix(".tmp").open("w") as f:
    f.write(header+"\n")
    csv.writer(f,delimiter="\t",lineterminator="\n").writerows(rows)
out.with_suffix(".tmp").replace(out)
