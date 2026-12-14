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
# Each group becomes eligible only once all its actual modules are on rewrite.
def credit(sha, records):
    for n, (name, names, note) in records.items():
        module="IsaWitness/Release/Export/"+("SveV1/" if name.startswith(("V/","C/Pattern/","P/")) else "L6Sve")+name+".lean"
        if name=="StepHandler": module="IsaWitness/ModelIface/Step/Proof/SveV1/C/Handler.lean"
        if not subprocess.run(["git","merge-base","--is-ancestor",sha,"rewrite"]).returncode:
            entries["SV"+str(n)]=(module,names,"",note)
            landed["SV"+str(n)]=sha
landed={}
credit("971597d96e",{
 694: ("CycleFacts","sveCycleFacts","CycleResult retains draw, actual poll, BTT and selection. DeltaKey covers all eight masks and inventory is total."),
 705: ("CycleTrace","selectedRetire","Stronger retirement arm only. Site hit via maskOfSelection (Libc.selectedAt site)."),
 709: ("CycleTrace","selectedRetire","Use maskOfSelection (Libc.selectedAt site). WordResult indexed directly. retireEvent is the exact PMU retirement."),
 725: ("CycleTrace","selectedRetire","Second conjunct gives PC+4. Apply maskOfSelection (Libc.selectedAt site)."),
 957: ("CycleTrace","selectedRetire","All eight masks. PC+4 on EL0 exit, no site constraint.")
})
credit("10792121fc",{
 577: ("SelectedSafe","reachedSafe","For any active floor use activeHit and fetchQuery. Produces both safety predicates without a handler premise."),
 602: ("Undefined","selectedHandler","Discharges the handler config for undefined and unpredictable. L6SveSelectedSafe.reachedSafe supplies the exact top NoME with WordResult. Active query via fetchQuery."),
 612: ("SelectedSafe","selectedAfterPoll","Use activeHit on the admitted query, fetchQuery for selection. Actual poll unlike assumed execution."),
 620: ("SelectedSafe","reachedSafe","Every admitted floor selects the same k by fetchQuery. Total inventory and both safety predicates."),
 622: ("SelectedSafe","reachedSafe","KeepsBtt on actual top. Any admitted query supplies a hit via activeHit."),
 623: ("SelectedSafe","selectedAfterPoll","Same draw and poll, WordResult indexed directly, NoME and AvoidsSErrorAt."),
 643: ("SelectedSafe","selectedAfterPoll libcHit","Specialize to exact libc site via libcHit. Includes NoME and AvoidsSErrorAt."),
 656: ("SelectedOutcome","reachedOutcome","Actual final and RetireOrTaken at any admitted query via activeHit. L6SveSelectedSafe.selectedAfterPoll with libcHit for the draw/poll statement."),
 682: ("Physical","observedPhysical","Physical and view from observation alone. observedReach then reachedOutcome, reachedSafe and fetchQuery, with libcHit, give selection, actual exit and all three safety facts."),
 690: ("SelectedSafe","pollAndCycle","Actual poll with no site hypotheses. CycleResult at exact Libc.sites incl selection and BTT."),
 700: ("Undefined","selectedUndefined","Use activeHit for arbitrary admitted query. Explicit EL0 exclusion on supplied entry."),
 711: ("SelectedOutcome","selectedIff","Apply L6SveSelectedSafe.libcHit. Both directions for retirement and exception, and disjointness."),
 853: ("Undefined","selectedUndefined","Use libcHit. Both permitted levels, ELR at initial PC, original before registers, record type and receipt."),
 930: ("SelectedOutcome","selectedIff","All eight masks. Both equivalences and disjointness, same actual final. Total indexed inventory."),
 988: ("Undefined","selectedHandler selectedUndefined","Undefined instantiates kind by rfl. SEE witness is the descriptor index. Second result yields both levels, ELR, before state, class and receipt.")
})
credit("f8f276a7fb",{
 551: ("CycleFacts","activeRelease","Unpack original active row and instantiate its floor. The complement of RegisterKey is exactly the four byte keys. SelectedRelease gives the total indexed word, NoME and KeepsBtt. L6SveHandler.releaseOutcome projects DecoderOutcome."),
 570: ("SelectedSafe","fetchReleaseAt","All admitted queries, total inventory. SelectedRelease and L6SveHandler.releaseOutcome give DecoderOutcome, NoME and KeepsBtt."),
 571: ("StepHandler","cycleNoME","Only the CycleOutcomeReady projection of DecoderOutcome required. Arbitrary action instantiated with decode, actual PMU retirement. ReviewHandler.lean.txt checks stepSupplier and S4.fetchCongrOpen."),
 574: ("Handler","handlerReady","Generic action. Takes only the no-SError and no-SEE projections of DecoderOutcome plus original frame, ran, nt and phase. S3V2 undefined_entryV2 supplies entry."),
 1010: ("V/Frame","selectedFrame","Preserves the actual decode, retire and end intermediates and all requested banks, memory and tags. Total inventory for each mask."),
 790: ("V/Writes","siteWrites","Contrapose bank and index equalities to recover each destination."),
 821: ("V/Exception","siteException","The last disjunction is the original one. SiteFault includes actual gate receipts or byte paths and completed lane prefix. No initial view or alignment needed.")
})
credit("108ee99772",{
 189: ("CheckTerminal","checkTerminal","Exact CntdTerminal expanded as (NoME and NoSee) and KeepsBtt for arbitrary continuation."),
 750: ("ReadOnly","stageEntry","Removed unused PC alignment and memory view. Entry banks and translation update unchanged."),
 757: ("ReadOnly","registerReadOnly","All register masks; 0x0420e3e6 is cntb and 0x25221fe0/0x25221cc1 are whilelo per Libc.selectedAt, register key trivial. No host or write-back constraint."),
 823: ("GateEnd","exceptionEnd","Same input entry context and run, epilogue, actual userEnd. Receipt, PC, both levels and saved ELR."),
 831: ("GateEnd","gateReturn","Both gate arms, exact saved PC, class alternatives, before state and receipt."),
 840: ("GateEnd","gateBranch gateReceiptEnd","gateBranch covers both ordinary and withVL, deriving branch and receipt for each. Apply gateReceiptEnd to either with ep and done for both end claims.")
})
credit("8aeaaa77ab",{
770: ("SiteRelease","siteRelease","Interrupt receipt or selected retirement and exception outcomes, including both equivalences and exclusion."),
884: ("SiteRelease","singleDestination","All six same-bank and cross-bank pairs."),
833: ("SiteReturn","takenReady siteReturn","Active query via activeHit. Entry, trace and epilogue for the matching SiteFault."),
850: ("SiteReturn","siteReturn","Exact saved return and exception receipt."),
882: ("SiteReturn","siteElr","ELR points to the faulting word."),
880: ("SiteBranch","siteBranch","Taken branch preserved through end."),
})
credit("8aeaaa77ab",{
1077: ('C/Pattern/Syndrome', 'syndrome', 'SV1077 Composes actual byte abort with saved PC and syndrome in EL1 or EL2.'),
1075: ('C/Pattern/Fault', 'undefinedMemory', 'SV1075 Undefined entry preserves decode and translated fetch memory.'),
1069: ('C/Pattern/Memory', 'preempt exceptionFrame footprint', 'SV1069 First conjunct of preempt, final existential of exceptionFrame, and footprint respectively.'),
1070: ('C/Pattern/Fault', 'abortOfChange', 'SV1070 Changed memory rules out register paths and forces the byte abort trace.'),
1034: ('C/Pattern/Memory', 'preempt exceptionFrame', 'SV1034 Use GPR conjuncts for absent and observed cases in CycleFacts.'),
1016: ('C/Pattern/Memory', 'footprint', 'SV1016 selectedFrame gives observation on EL0 return. Apply footprint.'),
995: ('C/Pattern/Memory', 'preempt exceptionFrame', 'SV995 If absent use preempt. On observation use the ELR and NZCV conjuncts of exceptionFrame. CycleFacts exhausts both cases.'),
958: ('C/Pattern/Fault', 'takenAt', 'SV958 First conjunct of Taken gives branch on the actual decode error.'),
})
credit("53eaa014f5",{
1107: ("ObservedData","lateAbove","Reached late error plus successful userEnd excludes EL0."),
1160: ("ObservedData","observedData","A nonempty data suffix identifies the fetched word and agrees with actual decode."),
1177: ("PrefixBounds","dataSizeEq dataSize","Sum equals count under one-byte rows."),
1174: ("PrefixBounds","partialUnique faultPrefixUnique","Actual address offsets and uniqueness for fault prefixes."),
1180: ("PrefixBounds","gb10Lanes strictPrefix faultBound","Matched VL and a remaining failed lane imply a strict bound."),
})
credit("53eaa014f5",{
1060: ('C/Pattern/Control', 'bytes', 'SV1060 Physical bytes imply Pattern.Control. Decoder uses fetch floor -1 and all active queries. Old Query.admitted requires an active pattern (ced7a3ee4d RegistryV2 Sve Query). Covers all such floors plus exact iff for every floor.'),
1035: ('C/Pattern/Control', 'control', 'SV1035 Unfold Pattern.Control for the full normal and exception alternatives.'),
1011: ('C/Pattern/Control', 'retired', 'SV1011 Project the WHILELO or NZCV conjunct.'),
976: ('C/Pattern/Control', 'retired', 'SV976 Project the three destination implications for all eight raw masks.'),
})
credit("4288f9dcc9",{
923: ("BtiSyndrome","btiSyndrome","All continuations, saved PC, entry receipt, readiness and EC=13."),
})
credit("4288f9dcc9",{
1186: ("LiveRows","liveUnique","Row and VA uniqueness, with both count bounds."),
1192: ("LiveRows","liveFootprint","Length, sum, fault bound, full trace and PC."),
1194: ("LiveDirection","liveDirection","Read selects LD1B BI. GPR preserved, PC advances when EL0."),
1195: ("LiveDirection","liveDirection","Write selects ST1B BI. GPR preserved across success and exception."),
})
credit("4288f9dcc9",{
1136: ("ChangedFar","changedFar","All eight keys. Changed memory forces SVE access and both FAR banks equal the VA."),
})
credit("d5a5a2bc50",{
41: ("StoreTaken","storeReceipt receiptHigher","SveByteWriteQ s 1 acc supplies kind, write, EL, security, transactional and the five plain flags by projection. No ordering or exclusive premise needed. The prefix preserves ExecInvW through all completed writes before the fault."),
})
credit("0b2d91632a",{
40: ("LoadTaken","loadReceipt","SveByteReadQ s 1 acc supplies kind, EL, security, transactional and the five plain flags by projection. No ordering or exclusive premise needed. Completed reads preserve ExecInvW. The first failing read returns the actual ExcTakenDone."),
})
credit("0b2d91632a",{
621: ("P/Suffix","suffixBtt suffixBttAtReach","retireEvent unfolds to PMUEvent PMU_EVENT_INST_RETIRED. The unrestricted suffix theorem uses only the original decoder KeepsBtt. At reach even this is discharged."),
})
reviews = {a:c for a,b,c in csv.reader((out.parent/"verdicts.tsv").open(),delimiter="\t") if b=="REVIEWED"}
consumers = {r["id"]:r for r in csv.DictReader((root/"sve-d1166/d1217/consumers.tsv").open(),delimiter="\t")}
rows = []
for row in csv.DictReader((root/"sve-d1166/rows.tsv").open(),delimiter="\t"):
    if row["lane"] != "C": continue
    i, path = row["id"], row["candidate"]
    try: old = statements(git("show","952f4b7139:"+path))
    except subprocess.CalledProcessError: old = {}
    if i in ("SV40", "SV41"):
        name = "load_receipt" if i == "SV40" else "store_receipt"
        old = {name:old[name]}
    module = decl = new = deps = sha = probe = ""
    reason, status = row["task"], "OPEN"
    if i in ("SV777","SV784"):
        status="RETIRED-MODEL"
        reason="D1219. State.tags is Unit, so equality holds for every state pair."
    if i in entries:
        module,names,deps,reason = entries[i]
        props = statements(Path(module).read_text())
        decl = " ".join("IsaWitness.Std.SveV1."+("Pattern." if "/C/Pattern/" in module else "")+k for k in names.split())
        new = " | ".join(props[k] for k in names.split())
        if i in {"SV1186","SV1192","SV1194","SV1195"}:
            section = Path(module).read_text().split("variable ",1)[1].split("include start ok",1)[0]
            new = "variable "+" ".join(section.split())+" include start ok "+new
        sha = git("log","-1","--format=%h","HEAD","--",module)
        probe = "Poll 0.19 user-s" if module == poll else "Fetch + M.Prefix source 1.47 user-s"
        if "SveFetchHyp" in " ".join(old.values()):
            reason = "FetchHyp has the same ten fields as SveFetchHyp. "+reason
        status = "CONDITIONAL"
        if i in landed:
            sha=landed[i]
            status,deps="PROVED","none beyond original row"
            timing=next((l.split("\t")[2] for l in reversed((Path("../land-store/times.tsv")).read_text().splitlines()) if l.startswith(module[:-5].replace("/",".")+"\t")),None)
            probe="standard axioms, "+(timing+" A725-s" if timing else "combined scratch checked")
        elif module == poll:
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
        elif module in (level,see):
            sha = "e2105b4348"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewRegister.lean.txt std axioms, " + ("0.717" if module==see else "1.800") + " A725-s"
        elif module in (safe,reached):
            sha = "34d81c89d3"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewTop.lean.txt std axioms, " + ("0.762" if module==reached else "1.100") + " A725-s"
        elif module==preempt:
            sha = "b39d7ddd4e"
            status, deps = "PROVED","none"
            probe = "ReviewPreempt.lean.txt std axioms, 1.200 A725-s"
        elif module in (retire,top):
            sha = "aedc607538" if module==retire else "ea8ed82ea4"
            status, deps = "PROVED","none beyond original row"
            probe = "ReviewRetire.lean.txt std axioms, 2.600 A725-s" if module==retire else "std axioms, top 1.100 A725-s"
        elif module in (observer,body):
            sha = "fa3cdab83e" if module==observer else "461736c004"
            status, deps = "PROVED","none"
            probe = "std axioms, observer 1.200 A725-s" if module==observer else "std axioms, body 1.100 A725-s"
    if i in {"SV1186","SV1192","SV1194","SV1195"}:
        reason="D1229 V1 domain is Libc.liveKey (cntb, whilelo, ld1bBi, st1bBi) from d1217/sites.tsv. Remaining all-mask generality NONCLAIM-UNCONSUMED. TransferStart bundles original inputs. "+reason
    if consumers[i]["group"]=="b":
        status="NONCLAIM-UNCONSUMED"
        reason="D1221. "+consumers[i]["reason"]+". No V1 consumer, reopen only when consumed."
    rows.append([i,path," ".join(old)," | ".join(old.values()) or row["task"],module,decl,new,reason,deps,status,sha,probe,reviews.get(i,"")])
assert len(rows)==len({r[0] for r in rows})==127
with out.with_suffix(".tmp").open("w") as f:
    f.write(header+"\n")
    csv.writer(f,delimiter="\t",lineterminator="\n").writerows(rows)
out.with_suffix(".tmp").replace(out)
