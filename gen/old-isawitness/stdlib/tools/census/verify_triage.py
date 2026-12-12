"""Triage of the census rows still on basis `verify` (v2.5).

Each row gets a group (what would close it), an owner, and release-needed (tier A: reached by the signer's
instruction forms) or post-release (tiers B-D). Groups are assigned by the function holding the site; a function
not listed falls in `misc`. Output census/verify-triage.tsv. Run from the package directory, after
classify_model_errors.py.
"""
import csv
from pathlib import Path

GROUPS = {
    "abort": ("l6-2", "theorem: AArch64_AbortSyndrome runs (no assertion failure) for every fault record the "
                      "translation produces", [
        "EncodeLDFSC", "AArch64_FaultSyndrome", "AArch64_InstructionAbort", "IsAsyncAbort", "IsDebugException",
        "IsExternalAbort", "IsExternalSyncAbort", "IsSecondStage", "IPAValid", "AArch64_ReportTagCheckFault",
        "AArch64_AccessIsTagChecked", "AArch64_ExceptionClass", "PFAR_set", "ELR_set__1"]),
    "gpc": ("l6-2", "RME off (readiness atom realmEL2 / no FEAT_RME on GB10): the granule protection check is "
                    "skipped, so its fault path is unreachable", [
        "EncodeGPCSC", "DecodeGPTBlock", "DecodeGPTContiguous", "DecodeGPTTable", "GPTWalk", "ReportAsGPCException",
        "GranuleProtectionCheck", "TakeGPCException"]),
    "profiling": ("burn-5", "PMU-on / profiling frames: PMUEvent / CountPMUEvents never error (pmuOff work), "
                            "SPE / BRBE / MPAM / SME / GCS off or config-only", [
        "CountPMUEvents", "PMUEvent__2", "PMUOverflowCondition", "SPEBranch__1", "UpdateBranchRecordBuffer",
        "AltPARTIDspace", "ImplementedSMEVectorLength", "ImplementedSVEVectorLength", "__ArmCertRequireVectorLength",
        "MaybeZeroSVEUppers", "FloorPow2", "StatisticalProfilingEnabled__1", "LookUpRIndex", "GetCurrentEXLOCKEN"]),
    "registers": ("math-1", "ParamCheck at execute callers (composition decode -> execute -> accessor); "
                            "accessors also called by other helpers need one more level", [
        "X_set", "X_read", "V_set", "Z_set", "P_set", "SPSR_set", "ShiftReg", "GetPSRFromPSTATE",
        "ELStateUsingAArch32", "FFR_set", "SCR_GEN_read", "SecurityStateAtEL"]),
    "cycle": ("burn-3", "(v2.5c) per-instruction cycle hook (__CycleEnd): the PMUCycle lemma (CountPMUEvents 31, "
                        "IncrementCycleCounter), generic counter tick, BRBE freeze", [
        "AArch64_PMUCycle", "PMUCountValue", "TestEventCNTP", "TestEventCNTV", "BRBETimeStamp",
        "AArch32_CheckTimerConditions"]),
    "loads": ("math-1", "a load-side covering theorem for AArch64_MemSingle_read (loadGPR covers Mem_read only)", [
        "AArch64_MemSingle_read__1", "Mem_read__1", "Mem_read__2", "AllInAlignedQuantity"]),
}
BY_FN = {f: (g, o, w) for g, (o, w, fs) in GROUPS.items() for f in fs}

rows = list(csv.DictReader(open("census/model-error-classes.tsv"), delimiter="\t"))
out = []
for r in rows:
    if r["basis"] != "verify":
        continue
    g, o, w = BY_FN.get(r["fn"], ("misc", "math-1", "per-row reading"))
    need = "release-needed" if r["tier"] == "A" else "post-release"
    out.append([r["id"], r["fn"], r["tier"], r["class"], r["msg"], g, o, need, w])
out.sort(key=lambda x: (x[7] != "release-needed", x[5], x[1], int(x[0])))
with open("census/verify-triage.tsv", "w") as f:
    f.write("id\tfn\ttier\tclass\tmsg\tgroup\towner\trelease\tcloses_by\n")
    for x in out:
        f.write("\t".join(x) + "\n")
from collections import Counter
print(Counter((x[7], x[5]) for x in out))
