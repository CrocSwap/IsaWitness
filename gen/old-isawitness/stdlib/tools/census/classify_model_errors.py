#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Classify the model-error census (census/model-error-sites.tsv) for user-level AArch64 execution.

Every site gets exactly one class:

  PARAM        condition reads only decode fields / caller arguments (no monadic source). That it HOLDS for
               every decode reaching the site is checked by tools/census/ParamCheck.lean (basis param-check);
               rows it cannot decide, and rows outside execute_* functions, stay basis verify (v2.5).
  DRAW-SAFE    asserts a ConstrainUnpredictable result lies in an allowed set; checked here against the C47 pick's
               finite codomain (model source), so it holds for every draw.
  ARITH        holds for every value of its operands (type-level width or arithmetic range).
  READY        discharged by an existing UserReady field (el0, aarch64, aa64el0, noAArch32Above,
               implementationParameters, securityEncoding).
  ATOM         needs a NEW readiness atom: the failing configuration is architecturally illegal (or a reserved
               encoding the OS never programs); the atom is a predicate on register bits, discharged by L2.
  EXHAUSTIVE   default arm / tail after an exhaustive match or always-exiting loop: unreachable on every state.
  CALLER       a callee precondition that every caller establishes (alignment split, loop bound, width = VL).
  DEAD-EL0     reached only by instructions that are UNDEFINED or trap at EL0 before the site (system, TLBI,
               cache maintenance by set/way, ERET, HVC, SMC, DCPS, reset), or after the PE has left EL0.
  DEAD-A32     reached only on AArch32 paths: dead under UserReady.aarch64 + noAArch32Above.
  FEATURE-OFF  reached only through a feature path (RME/GPC, BRBE, SPE, TME, GCS, MPAM, MEC) whose use is a
               readiness atom of its own (listed) or is excluded by the quiet configuration.
  QUIET        reachable only outside a quiet configuration (self-hosted debug on, PMU user access on); the
               quiet configuration is a deployment constraint, stated above this library.
  FINDING      reachable on legal states: the schema needs an explicit outcome (or a premise above this library).

Each row also carries `basis`: `mech` (decided by the rule's guard shape), `read` (code read for this site) or
`verify` (to be confirmed by a Lean lemma). Run from the package directory.
"""
import csv
import hashlib
import re
import sys
from pathlib import Path

SITES = Path("census/model-error-sites.tsv")
OUT = Path("census/model-error-classes.tsv")
ATOMS_OUT = Path("census/readiness-atoms.tsv")
MODEL_FN = Path(".model/ArmFull/Fn")

# ---- readiness atoms (new, for schema v2.4) -------------------------------------------------------------------
ATOMS = {
    "debugResources": "Debug resource parameters well formed: 2 <= NUM_BREAKPOINTS <= limit, 2 <= NUM_WATCHPOINTS "
                      "<= limit (limit 64 with v8.9 debug and no AArch32 EL1, else 16), 1 <= __num_ctx_breakpoints <= "
                      "NUM_BREAKPOINTS (C27cEnsureDebugConfig, run every cycle).",
    "pmuCounters": "0 <= number of PMU event counters <= 31 (ImpDefInt 'Number of event counters'; CountPMUEvents and "
                   "PMUOverflowCondition run every cycle).",
    "paMax": "AArch64.PAMax() is one of 32/36/40/42/44/48/52/56 (ImpDefInt 'Maximum Physical Address Size').",
    "dczidBlockSize": "DCZID_EL0.BS gives a block of at most MAX_ZERO_BLOCK_SIZE bytes and, with MTE, at least "
                      "TAG_GRANULE (DC ZVA, used by libc memset at EL0).",
    "brbeRecords": "With FEAT_BRBE, BRBIDR0_EL1.NUMREC is one of 8/16/32/64 (GetBRBENumRecords, on the branch hook).",
    "res0Walk": "Translation-control fields that are RES0 without their feature read as 0: TCR_ELx.DS without "
                "FEAT_LPA2, D128 without FEAT_D128, MTX without FEAT_MTE_NO_ADDRESS_TAGS (EncodeLDFSC levels -1/-2, "
                "PAC bottom bit with MTX).",
    "mairEncodings": "MAIR_ELx attribute fields use only encodings defined for the implemented features (XS needs "
                     "FEAT_XS, Tagged needs FEAT_MTE2; S1DecodeMemAttrs / DecodeLDFAttr reserved arms).",
    "rmeDependencies": "FEAT_RME implies FEAT_LSE, FEAT_HAFDBS (AF and DBM), FEAT_DoubleFault and FEAT_SEL2 "
                       "(TakeGPCException / GPICheck asserts).",
    "gptConfig": "With FEAT_RME and GPCCR_EL3.GPC = 1: GPCCR_EL3.PPS, PGS and L0GPTSZ hold defined encodings with "
                 "L0GPTSZ < PPS (DecodePPS/DecodePGS/GPTL0Size reserved arms, GPTWalk/GPTLevel*Index bounds).",
    "pacTxSZ": "(v2.5, OS-owned configuration input; Lean atom IsaWitness.Std.PacTxSZWellFormed, discharged for GB10 by IsaWitness.Chip.GB10.vheHostPacTxSZ at main 222c754) The EL0 translation regime's T0SZ and T1SZ are at least 10 (TCR_EL1, or TCR_EL2 under E2H=1 "
               "and TGE=1; both layouts put T0SZ at 5:0 and T1SZ at 21:16). An out-of-range TxSZ is CONSTRAINED "
               "UNPREDICTABLE; on the Constraint_NONE pick the PAC code uses it raw and Auth/AddPAC assert "
               "bottom_PAC_bit = 64 - TxSZ <= 54.",
    "realmEL2": "A Realm security state below EL3 has EL2 enabled (AArch64_FullTranslate; follows RME's R_GHMDB).",
}

READY_EXISTING = {"el0", "aarch64", "aa64el0", "noAArch32Above", "implementationParameters", "securityEncoding"}

# ---- per-function rules: fn -> (class, detail, basis) or a callable(row) -> tuple ------------------------------
A32 = ("DEAD-A32", "AArch32 path", "mech")


def el_match_default(r):
    return ("EXHAUSTIVE", "default arm after all four 2-bit EL values", "mech")


def aarch32_query(r):
    return ("READY", "aarch64 + noAArch32Above (UsingAArch32/ELUsingAArch32 are false)", "mech")


def exception_class(r):
    if r["kind"] == "UnreachableCall":
        return ("EXHAUSTIVE", "exception-type match default", "read")
    c = r["cond"]
    if c.startswith("!from_32"):
        return ("READY", "aarch64: from_32 = UsingAArch32() = false", "mech")
    if c.startswith("from_32 ||"):
        return ("READY", "A64 instructions are 32 bits: il = 1", "verify")
    return ("DEAD-A32", "exception type raised only by AArch32 instructions", "read")


def pac_bits(r):
    c = r["cond"]
    if c.startswith("!mtx"):
        return ("ATOM", "res0Walk", "read")
    if "HaveEnhancedPAC2" in r["defs"]:
        return ("ATOM", "res0Walk", "read")  # MTX only with FEAT_MTE_NO_ADDRESS_TAGS (implies PAuth2)
    # bottom_PAC_bit = 64 - TxSZ. An out-of-range TxSZ draws C47PickRESTnSZ; on Constraint_NONE the raw TxSZ (0..63)
    # is used, so no clamp holds. bottom - 1 in [0,63] always holds; an upper bound on bottom holds by the guard
    # tbi && bottom < 55 when the path is under tbi = true, and otherwise needs TxSZ >= 10 (atom pacTxSZ).
    g = r.get("guards", "")
    under_tbi = any(t.strip() == "tbi = true" for t in g.split("⟸"))
    upper = "56 bottom_PAC_bit" in c or "64 bottom_PAC_bit" in c or "≤b54" in c.replace(" ", "")
    if not upper and "bottom_PAC_bit" in c:
        return ("ARITH", "bottom_PAC_bit = 64 - TxSZ with TxSZ in [0,63]: bottom - 1 in [0,63]", "verify")
    if upper and under_tbi:
        return ("ARITH", "guard tbi && bottom_PAC_bit < 55 bounds bottom_PAC_bit <= 54", "verify")
    return ("ATOM", "pacTxSZ", "read")
    return ("ATOM", "pacTxSZ", "read")


def take_exception(r):
    if "SDD" in r["defs"]:
        return ("READY", "target EL3 is never the target of an EL0 exception without HaveEL(EL3)", "verify")
    return ("READY", "HaveEL(EL0) and HaveEL(EL1) are constantly true in the model; an EL2/EL3 target or regime is used "
                   "only when that EL is implemented", "read")


def have_el(r):
    d = r["defs"]
    if "HaveEL el" in d or "HaveEL target_el" in d or "HaveEL ArmFull.Functions.EL1" in d:
        return ("READY", "HaveEL(EL0) and HaveEL(EL1) are constantly true in the model; an EL2/EL3 target or regime is used "
                   "only when that EL is implemented", "read")
    return ("READY", "regime is AArch64 (noAArch32Above)", "mech")


def mem_single(r):
    return ("CALLER", "Mem_read__2/Mem_set__2 call MemSingle only on an aligned quantity (LSE2: within 16 bytes)",
            "read")


def debug_cfg(r):
    return ("ATOM", "debugResources", "read")


def pmu(r):
    if "HaveAArch64" in r["defs"]:
        return ("READY", "aa64el0 implies HaveAArch64", "mech")
    if "INSTRUCTION_COUNTER_ID" in r["defs"] and "HavePMUv3ICNTR" in r["heads"]:
        return ("ATOM", "pmuCounters", "read")
    return ("ATOM", "pmuCounters", "read")


def encode_ldfsc(r):
    if r["kind"] == "UnreachableCall":
        return ("EXHAUSTIVE", "level match default", "read")
    h = r["heads"]
    if "UsingAArch32" in h:
        return aarch32_query(r)
    if "HaveRASExt" in h:
        return ("FINDING", "parity/ECC fault status without RAS: external-abort family (see HandleExternalAbort)",
                "read")
    if "HaveMTE2Ext" in h:
        return ("CALLER", "tag-check faults are raised only with FEAT_MTE2", "verify")
    return ("ATOM", "res0Walk", "read")


def gpc(r):
    if r["fn"] == "TakeGPCException" and "HaveRME" not in r["defs"]:
        return ("ATOM", "rmeDependencies", "read")
    if r["fn"] == "GPICheck" and r["kind"] != "UnreachableCall":
        return ("ATOM", "rmeDependencies", "read")
    if r["fn"] in ("GPTWalk", "GPTLevel0Index", "GPTLevel1Index", "DecodePPS", "DecodePGS", "GPTL0Size"):
        return ("ATOM", "gptConfig", "read")
    if r["kind"] == "UnreachableCall":
        return ("EXHAUSTIVE", "GPT encoding match default", "read")
    return ("FEATURE-OFF", "granule protection runs only with FEAT_RME (caller guard HaveRME)", "verify")


RULES = {
    # AArch32-only machinery
    **{f: A32 for f in [
        "AArch32_DefaultTEXDecode", "AArch32_EncodeAsyncErrorSyndrome", "AArch32_EnterHypMode",
        "AArch32_EnterHypModeInDebugState", "AArch32_EnterMode", "AArch32_EnterModeInDebugState",
        "AArch32_EnterMonitorMode", "AArch32_EnterMonitorModeInDebugState", "AArch32_ExceptionClass",
        "AArch32_RemappedTEXDecode", "AArch32_S1TTWParamsEL30", "AArch32_TakePhysicalSErrorException",
        "AArch32_TakeVirtualFIQException", "AArch32_TakeVirtualIRQException", "AArch32_TakeVirtualSErrorException",
        "RBankSelect", "Rmode_set", "AArch64_MaybeZeroRegisterUppers", "AArch64_VectorCatchException",
        "GetPSRFromPSTATE"]},
    # reset and EL1+-only instructions
    **{f: ("DEAD-EL0", "reset / EL1+ system instruction: UNDEFINED or trapped at EL0 before the site", "mech")
       for f in [
        "TakeReset", "AArch64_TakeReset", "AArch32_TakeReset", "AArch64_IMPDEFResets", "EncodePARange",
        "EncodeVARange", "AArch64_TLBI_ALL", "AArch64_TLBI_ASID", "AArch64_TLBI_IPAS2", "AArch64_TLBI_PAALL",
        "AArch64_TLBI_RIPAS2", "AArch64_TLBI_RPA", "AArch64_TLBI_RVA", "AArch64_TLBI_RVAA", "AArch64_TLBI_VA",
        "AArch64_TLBI_VAA", "AArch64_TLBI_VMALL", "AArch64_TLBI_VMALLS12", "AArch64_TLBIP_IPAS2",
        "AArch64_TLBIP_RIPAS2", "AArch64_TLBIP_RVA", "AArch64_TLBIP_RVAA", "AArch64_TLBIP_VA", "AArch64_TLBIP_VAA",
        "TLBIRange", "TLBIPRange", "HasLargeAddress", "AArch64_CallHypervisor", "AArch64_CallSecureMonitor",
        "DCPSInstruction", "DebugExceptionReturnSS", "IllegalExceptionReturn", "ELR_read", "ELR_read__1",
        "SPSR_read"]},
    "AArch64_DC": ("DEAD-EL0", "DC IVAC / set-way: UNDEFINED at EL0 (DC CIVAC/CVAC go through other arms)", "read"),
    "AArch64_SysRegRead": lambda r: (("QUIET", "PMU user access off (PMUSERENR_EL0.EN = 0)", "read")
                                     if "PMSELR" in r["defs"] else
                                     ("DEAD-EL0", "EL1 register (ERRSELR_EL1 / BRB records): trapped at EL0", "read")),
    "AArch64_SysRegWrite": ("QUIET", "PMU user access off (PMUSERENR_EL0.EN = 0)", "read"),
    "PMUCounterMask": ("QUIET", "PMU register access from EL0 needs PMUSERENR_EL0.EN", "read"),
    "AArch64_SystemAccessTrapSyndrome": ("EXHAUSTIVE", "trap-class match default", "read"),
    "AArch64_SystemAccessTrap": lambda r: ("READY", "HaveEL(EL0) and HaveEL(EL1) are constantly true in the model; an EL2/EL3 target or regime is used "
                   "only when that EL is implemented", "read"),
    "TrapPACUse": lambda r: ("READY", "HaveEL(EL0) and HaveEL(EL1) are constantly true in the model; an EL2/EL3 target or regime is used "
                   "only when that EL is implemented", "read"),
    "AArch64_CheckForWFxTrap": lambda r: ("READY", "HaveEL(EL0) and HaveEL(EL1) are constantly true in the model; an EL2/EL3 target or regime is used "
                   "only when that EL is implemented", "read"),
    "AArch64_WFxTrap": ("READY", "target EL > PSTATE.EL = EL0", "mech"),
    "WFETrapDelay": ("CALLER", "routed to EL2 only when EL2Enabled", "verify"),
    "SMEAccessTrap": ("READY", "target EL >= 1 > EL0", "mech"),
    # exception entry
    "AArch64_TakeException": take_exception,
    "AArch64_TakeExceptionInDebugState": ("QUIET", "debug state (Halted) needs external debug", "read"),
    "AArch64_ExceptionClass": exception_class,
    "MaybeZeroSVEUppers": aarch32_query,
    "ELR_set__1": ("CALLER", "called after PSTATE.EL is set to the target EL (>= 1)", "verify"),
    **{f: el_match_default for f in ["SCTLR_read", "SPSR_set", "ELIsInHost", "VBAR_read", "TranslationRegime",
                                     "ELR_set", "ESR_set", "FAR_set", "AltPIdSecure", "AltPIdRealm"]},
    "GetCurrentEXLOCKEN": ("FEATURE-OFF", "GCS exception lock: EXLOCK only at EL1+ (FEAT_GCS)", "verify"),
    "GCSPCRSelected": ("EXHAUSTIVE", "all four EL values return before the tail", "read"),
    "PFAR_set": lambda r: (el_match_default(r) if r["kind"] == "UnreachableCall" else
                           ("FINDING", "PFAR written on external aborts / GPC faults: external-abort family", "verify")),
    "AArch64_EncodeSyncErrorSyndrome": ("FINDING", "external-abort family (syndrome of a sync external abort)",
                                        "read"),
    "AArch64_EncodeAsyncErrorSyndrome": ("FINDING", "SError family: asynchronous external aborts", "read"),
    "EncodeSDFSC": ("EXHAUSTIVE", "fault-status match default", "read"),
    "SecurityStateAtEL": lambda r: (("READY", "securityEncoding (NSE:NS encodings)", "read")
                                    if r["kind"] == "UnreachableCall" else
                                    ("CALLER", "SecurityStateAtEL(EL2) is called only when EL2 is enabled", "verify")),
    "SCR_GEN_read": ("CALLER", "every caller guards with HaveEL(EL3)", "verify"),
    "UsingAArch32": lambda r: (("READY", "aarch64 (nRW = 0)", "mech") if r["cond"].startswith("!aarch32") else
                               ("READY", "aa64el0 implies HaveAArch64, so the !HaveAArch64 arm is dead", "mech")),
    "ThisInstrAddr": ("READY", "N = 64 on AArch64 paths", "mech"),
    "BranchTo": aarch32_query, "BranchToAddr": aarch32_query,
    "AArch64_BranchAddr": lambda r: (aarch32_query(r) if "UsingAArch32" in r["heads"] else
                                     ("ARITH", "AddrTop returns 55 or 63", "mech")),
    "BranchTargetCheck": ("CALLER", "called only when HaveBTIExt; AArch64", "verify"),
    "AddrTop": have_el, "EffectiveTBI": have_el, "EffectiveMTX": have_el, "EffectiveTCMA": have_el,
    "AddPAC": lambda r: (("READY", "S1TranslationRegime at EL0 is EL1 or EL2", "read") if "S1TranslationRegime"
                         in r["defs"] else pac_bits(r)),
    "Auth": pac_bits, "Strip": pac_bits,
    # interrupts (WFI/WFE/ESB paths)
    **{f: ("READY", "taken at EL0 with AArch64 EL1 (noAArch32Above); virtual ones only when EL2Enabled and TGE = 0 "
                    "(caller routing)", "verify")
       for f in ["AArch64_TakeVirtualFIQException", "AArch64_TakeVirtualIRQException",
                 "AArch64_TakeVirtualSErrorException", "AArch64_TakePhysicalFIQException",
                 "AArch64_TakePhysicalIRQException", "AArch64_vESBOperation"]},
    "execute_aarch64_instrs_system_hints": ("EXHAUSTIVE", "hint-kind match default", "read"),
    # debug (self-hosted) and profiling hooks
    "C27cEnsureDebugConfig": debug_cfg,
    "NumContextAwareBreakpointsImplemented": debug_cfg,
    "AArch64_BreakpointMatch": lambda r: (aarch32_query(r) if "ELUsingAArch32" in r["heads"] else
                                          ("CALLER", "n < NumBreakpointsImplemented (caller loop)", "read")),
    "AArch64_WatchpointMatch": lambda r: (aarch32_query(r) if "ELUsingAArch32" in r["heads"] else
                                          ("CALLER", "n < NumWatchpointsImplemented (caller loop)", "read")),
    "AArch64_CheckBreakpoint": lambda r: (aarch32_query(r) if "ELUsingAArch32" in r["heads"] else
                                          ("READY", "A64 instruction size 4", "mech")),
    "AArch64_CheckWatchpoint": aarch32_query,
    "AArch64_BreakpointValueMatch": ("QUIET", "breakpoint match runs only with self-hosted debug enabled", "read"),
    "AArch64_WatchpointByteMatch": ("QUIET", "watchpoint match runs only with self-hosted debug enabled", "read"),
    "AArch64_BreakpointException": ("READY", "PSTATE.EL = EL0 != EL3", "mech"),
    "AArch64_WatchpointException": ("READY", "PSTATE.EL = EL0 != EL3", "mech"),
    "GetBRBENumRecords": ("ATOM", "brbeRecords", "read"),
    "BRBEBranch": ("FEATURE-OFF", "BRBE recording (quiet configuration: BRBE off)", "read"),
    "BRBEException": ("FEATURE-OFF", "BRBE recording (quiet configuration: BRBE off)", "read"),
    "FilterBranchRecord": ("EXHAUSTIVE", "branch-type match default", "read"),
    "SPEBranch__1": ("FEATURE-OFF", "SPE sampling (quiet configuration: SPE off)", "read"),
    "SPESetDataPhysicalAddress": ("FEATURE-OFF", "SPE sampling (quiet configuration: SPE off)", "read"),
    "StatisticalProfilingEnabled__1": ("EXHAUSTIVE", "EL3 arm after the exhaustive owning-EL match", "verify"),
    "CountPMUEvents": pmu, "PMUOverflowCondition": pmu,
    # vector length
    "ImplementedSVEVectorLength": ("READY", "implementationParameters", "mech"),
    "ImplementedSMEVectorLength": ("READY", "implementationParameters", "mech"),
    "Z_set": ("CALLER", "writers pass width = CurrentVL", "verify"),
    "P_set": ("CALLER", "writers pass width = CurrentVL / 8", "verify"),
    "FFR_set": ("CALLER", "writers pass width = CurrentVL / 8", "verify"),
    # memory / translation
    "AArch64_MemSingle_read__1": mem_single, "AArch64_MemSingle_set__1": mem_single,
    "AArch64_MemZero": ("ATOM", "dczidBlockSize", "read"),
    "AArch64_PAMax": ("ATOM", "paMax", "read"),
    "EncodeLDFSC": encode_ldfsc,
    "DecodeLDFAttr": ("ATOM", "mairEncodings", "read"),
    "S1DecodeMemAttrs": ("ATOM", "mairEncodings", "read"),
    "AArch64_MAIRAttr": ("ARITH", "AttrIndx has 3 bits (4 only with FEAT_AIE)", "mech"),
    "AArch64_EffectiveTCF": ("READY", "EL0 execution, no AArch32 above EL0, and a valid security encoding give "
                            "a supported translation regime for every requested level. The reserved TCF mode "
                            "uses a total bounded selector.", "verify"),
    "AArch64_AllocationTagAccessIsEnabled": ("EXHAUSTIVE", "EL match default", "read"),
    "StoreOnlyTagCheckingEnabled": ("CALLER", "called only with FEAT_MTE_STORE_ONLY", "verify"),
    "StageOA": ("ARITH", "TranslationSize + ContiguousSize <= 55 for every granule/level", "verify"),
    "AArch64_S2SLTTEntryAddress": ("FEATURE-OFF", "stage 2 walk: needs EL2 stage 2 enabled (off at EL0 under a "
                                                  "host regime with HCR_EL2.{E2H,TGE} = 1)", "verify"),
    "AArch64_GetS2TLBContext": ("CALLER", "stage 2 runs only when EL2Enabled", "verify"),
    "AArch64_GetS2TTWParams": ("EXHAUSTIVE", "security-state match default", "read"),
    "AArch64_SS2TTWParams": ("EXHAUSTIVE", "PA-space match default", "read"),
    "AArch64_HaveS2TG": ("CALLER", "stage 2 runs only when EL2 is implemented", "verify"),
    "AArch64_S1Translate": ("FEATURE-OFF", "TLB hit path: model TLB disabled (quiet configuration); a hit requires a valid "
                                           "entry", "verify"),
    "AArch64_S2Translate": ("FEATURE-OFF", "TLB hit path: model TLB disabled (quiet configuration)", "verify"),
    "AArch64_FullTranslate": ("ATOM", "realmEL2", "read"),
    "AArch64_TTWalkMECID": ("FEATURE-OFF", "FEAT_MEC Realm walks", "read"),
    "MAP_vPARTID": ("ARITH", "vPARTID reduced modulo VPMR_MAX + 1 <= 8", "verify"),
    "GranuleProtectionCheck": gpc, "GPTWalk": gpc, "GPTLevel0Index": gpc, "GPTLevel1Index": gpc, "GPICheck": gpc,
    "DecodePPS": gpc, "DecodePGS": gpc, "GPTL0Size": gpc, "ReportAsGPCException": gpc, "TakeGPCException": gpc,
    # external aborts / RAS
    "HandleExternalAbort": ("FINDING", "external abort on a user access: the memory interface may return a "
                                       "SyncExternal fault; needs an explicit outcome or a no-external-abort premise",
                            "read"),
    "AArch64_PEErrorState": ("FINDING", "asserts !FaultIsCorrected() on an UNKNOWN boolean draw: a model error on "
                                        "every external abort whose draw is true", "read"),
    "AArch64_SyncExternalAbortTarget": ("FINDING", "external-abort family", "read"),
    "gic_read_ram": ("FINDING", "GIC device read outside its RAM: needs a premise that user mappings do not cover "
                                "the GIC window", "read"),
    "RestoreTransactionCheckpoint": ("FEATURE-OFF", "FEAT_TME: transaction failure path (model gap if TME is "
                                                    "implemented and used)", "read"),
    # ArmCert splices and generic helpers
    "C27bSelect": lambda r: (
        ("CALLER", "the mask built by the caller must contain at least one allowed index", "verify")
        if r["kind"] == "assert" else
        ("CALLER", "the bounded rank scan returns before the trailing Unreachable call", "verify")
    ),
    "ConstrainUnpredictable": ("EXHAUSTIVE", "match over all Unpredictable kinds", "read"),
    "Unreachable": ("EXHAUSTIVE", "the function itself; its call sites are classified individually", "mech"),
    "ImpDefBool": ("EXHAUSTIVE", "every IMPDEF name used in the closure is in the C47 table", "verify"),
    "ImpDefInt": ("EXHAUSTIVE", "every IMPDEF name used in the closure is in the C47 table", "verify"),
    "ImpDefBits": ("EXHAUSTIVE", "every IMPDEF name used in the closure is in the C47 table", "verify"),
    "execute_aarch64_instrs_float_convert_int": ("ARITH", "per-op arm: fsize = fltsize unless CVT_ItoF with merge, "
                                                          "which is not that arm", "verify"),
    "execute_aarch64_instrs_float_convert_fix": ("ARITH", "per-op arm: fsize = fltsize on the FtoI arm", "verify"),
    "decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed":
        ("PARAM", "size from LowestSetBit(imm5) under the decode guard", "mech"),
}


# fuel-bounded loops (fuel 1048576): the loop fails only if it runs that many iterations
FUEL = {
    "AArch64_S1Walk": ("ARITH", "one iteration per translation level (at most 5)", "verify"),
    "AArch64_S2Walk": ("ARITH", "one iteration per translation level (at most 5)", "verify"),
    "AArch64_S1Translate": ("ARITH", "hardware AF/DB update retry: the sequential model's compare-and-swap "
                                     "succeeds on the first attempt", "verify"),
    "AArch64_S2Translate": ("ARITH", "hardware AF/DB update retry: the sequential model's compare-and-swap "
                                     "succeeds on the first attempt", "verify"),
    "BranchEncCycleCount": ("ARITH", "shifts a cycle count below 2^20: at most 20 iterations", "verify"),
    "ImplementedSVEVectorLength": ("READY", "implementationParameters: at most 5 halvings from 2048", "verify"),
    "ImplementedSMEVectorLength": ("READY", "implementationParameters: at most 5 halvings from 2048", "verify"),
    "FloorPow2": ("ARITH", "one iteration per bit of a vector-length operand", "verify"),
    "FPRoundBase__1": ("FINDING", "mantissa normalisation over the SailReal carrier terminates only for a lawful "
                                  "carrier; the schema quantifies every carrier (RealBtiStep)", "read"),
    "RecipSqrtEstimate": ("FINDING", "scaling loop over the SailReal carrier: same carrier-law condition as "
                                     "FPRoundBase__1", "read"),
    "AArch32_S1WalkLD": A32, "AArch32_S1WalkSD": A32, "AArch32_S2Walk": A32,
}


def decode_default(r):
    # assertFalse/Exit/Unreachable at the default arm of a decode-field match: the fields cover every value.
    return ("EXHAUSTIVE", "decode-field match default", "mech")


# (v2.5) Model defects: sites reachable on legal states through a CONSTRAINED UNPREDICTABLE choice, which the site
# scan sees as parameter-only. Each is a named residual outcome (IsaWitness.Std.ModelDefect) and an upstream report
# candidate; Doug decides on reporting.
DEFECTS = {
    ("execute_aarch64_instrs_memory_exclusive_pair", "sail-inputs/15-instrs64.sail:28984.58-28984.59"):
        ("FINDING", "MODEL DEFECT: LDXP/LDAXP sz = 1 (128-bit) with Rt = Rt2: Unpredictable_LDPOVERLAP resolved to "
         "Constraint_UNKNOWN (rt_unknown) reaches this assert with datasize = 128; reachable on legal states "
         "(found by l6-2)", "defect:IsaWitness.Std.ModelDefect.ldxpOverlap128"),
}


# (v2.5) Functions reached only on AArch32 paths: every site in them is DEAD-A32, whatever its shape.
A32_ONLY = {
    # called only by AArch32 fault reporting (AArch32_CommonFaultStatus, AArch32_PARFaultStatusSD,
    # AArch32_ReportDataAbort, AArch32_TakeVirtualSErrorException)
    "EncodeSDFSC": ("DEAD-A32", "called only by AArch32 fault reporting", "read"),
    "AArch32_FaultSyndrome": ("DEAD-A32", "AArch32 fault syndrome", "read"),
    "AArch32_WriteMode": ("DEAD-A32", "AArch32 mode write", "read"),
    "Rmode_set": ("DEAD-A32", "called only by R_set, AArch32_ResetGeneralRegisters and AArch32 execute functions",
                  "read"),
    "LookUpRIndex": ("DEAD-A32", "AArch32 banked-register index: called only by Rmode_read / Rmode_set and "
                     "AArch64_AArch32SystemAccessTrapSyndrome (AArch32 MCR/MRC traps)", "read"),
    "Rmode_read": ("DEAD-A32", "called only by R_read (AArch32 *SysReg*32 accessors) and AArch32 execute functions",
                   "read"),
    "AArch32_PMUCycle": ("DEAD-A32", "__CycleEnd calls it only when UsingAArch32()", "read"),
    "AArch32_IncrementEventCounter": ("DEAD-A32", "called only by AArch32_PMUCycle", "read"),
    # not AArch32, but decided by the function alone in the same way
    # (v2.5c) rows from the cycle-hook root (__CycleEnd: PMU cycle, generic counter tick, BRBE freeze)
    "AArch32_CheckTimerConditions": ("CALLER", "asserts !HaveAArch64(): its only caller GenericCounterTick calls it "
                                     "only when !HaveAArch64() (else AArch64_CheckTimerConditions)", "read"),
    "TestEventCNTP": ("ARITH", "event-stream bit n = CNTHCTL_EL2.EVNTI (4 bits), + 8 when EVNTIS: 0 <= n <= 23",
                      "verify"),
    "TestEventCNTV": ("ARITH", "event-stream bit n = CNTKCTL_EL1 / CNTHCTL_EL2.EVNTI (4 bits), + 8 when EVNTIS: "
                      "0 <= n <= 23", "verify"),
    "BRBETimeStamp": lambda r: (
        ("EXHAUSTIVE", "TS_el1 default arm: BRBCR_EL1.TS = 00 (and 10 without ECV) is re-drawn by "
                       "ConstrainUnpredictableBits EL1TIMESTAMP, whose allowed set (C27bSimpleAllowed) excludes 0 "
                       "and admits 2 only with HaveECVExt; so TS_el1 is 01, 10 or 11 on every state", "read")
        if r["kind"] == "UnreachableCall" else
        ("EXHAUSTIVE", "TS_el2 = 10 without ECV is re-drawn by ConstrainUnpredictableBits EL2TIMESTAMP, whose allowed "
                       "set (C27bSimpleAllowed) admits 2 only with HaveECVExt; so the 10 arm runs only when "
                       "HaveECVExt() holds, on every state", "read")),
    # idx ranges over 0 .. GetNumEventCounters() - 1 (ImpDefInt 'Number of event counters' <= 31), so 0 <= idx < 31
    "AArch64_PMUCycle": ("ATOM", "pmuCounters", "read"),
    "PMUCountValue": ("CALLER", "asserts 0 <= n < 31: both callers (AArch64_PMUCycle, AArch32_IncrementEventCounter) "
                      "assert idx < 31 immediately before AArch64_IncrementEventCounter idx", "read"),
    "RestoreTransactionCheckpointParameterised": ("FEATURE-OFF", "FEAT_TME: called only by "
                                                  "RestoreTransactionCheckpoint (transaction failure path)", "read"),
    "FailTransaction__1": ("CALLER", "asserts !retry || !interrupt: every call passes interrupt = false, or "
                                     "retry = p with interrupt = !p", "read"),
}


def classify(r):
    fn, cls, kind = r["fn"], r["cls"], r["kind"]
    if (fn, r["msg"]) in DEFECTS:
        return DEFECTS[(fn, r["msg"])]
    if fn in A32_ONLY:
        return A32_ONLY[fn](r) if callable(A32_ONLY[fn]) else A32_ONLY[fn]
    if cls == "param":
        # (v2.5) The site scan shows only that the condition reads no monadic source; it does not check that the
        # condition holds for every decode / argument reaching the site (LDXP 128-bit, site 401, failed it). The truth
        # check is pending, so the basis is `verify`, not `mech`.
        return ("PARAM", "decode fields / arguments only (truth for reaching values unchecked)", "verify")
    if cls == "draw":
        return None  # filled by draw_check
    if kind == "FuelLoop":
        return FUEL.get(fn, ("UNCLASSIFIED", "", ""))
    rule = RULES.get(fn)
    if rule is None and fn.startswith("decode_"):
        return decode_default(r)
    if rule is None:
        return ("UNCLASSIFIED", "", "")
    return rule(r) if callable(rule) else rule


def load_picks():
    picks = {}
    for f in sorted(MODEL_FN.glob("M*.lean")):
        src = f.read_text()
        for m in re.finditer(r"^def C47Pick(\w+) \(_ : Unit\) : SailM Constraint := do\n(.*?)(?=^def |\Z)", src,
                             re.S | re.M):
            picks[m.group(1)] = set(re.findall(r"Constraint_(\w+)", m.group(2)))
    return picks


def draw_check(r, picks):
    m = re.search(r"Unpredictable_(\w+)", r["defs"])
    allowed = set(re.findall(r"Constraint_(\w+)", r["cond"]))
    if m and m.group(1) in picks and allowed:
        if picks[m.group(1)] <= allowed:
            return ("DRAW-SAFE", f"C47Pick{m.group(1)} codomain {sorted(picks[m.group(1)])} within the asserted set",
                    "mech")
        return ("FINDING", f"C47Pick{m.group(1)} may return {sorted(picks[m.group(1)] - allowed)}", "mech")
    return ("ARITH", "width of a drawn bitvector / arithmetic range fixed by the caller's type", "verify")


# Rows whose arithmetic core is a proved lemma (IsaWitness/Std/Census/Verify.lean), keyed by (function, message).
# basis "lemma:<name>" replaces "verify"; a remaining caller fact stays in the detail.
LEMMAS = {
    ("C27bSelect", ""): "IsaWitness.Std.Census.c27bSelect_ne_unreachable",
    ("AArch64_EffectiveTCF", ""): "IsaWitness.Std.Census.effectiveTCF_runs",
    ("StageOA", "sail-inputs/03-v8_base.sail:20065.53-20065.54"): "IsaWitness.Std.Census.stageOA_msb_bounds",
    ("StageOA", "sail-inputs/03-v8_base.sail:20066.39-20066.40"): "IsaWitness.Std.Census.stageOA_msb_bounds",
    ("MAP_vPARTID", "sail-inputs/03-v8_base.sail:11619.48-11619.49"): "IsaWitness.Std.Census.mapVPartid_virt_bounds",
    ("TestEventCNTP", "sail-inputs/03-v8_base.sail:18373.46-18373.47"): "IsaWitness.Std.Census.eventStream_n_bounds",
    ("TestEventCNTV", "sail-inputs/03-v8_base.sail:18424.46-18424.47"): "IsaWitness.Std.Census.eventStream_n_bounds",
    # (boss/Doug decision on row 632) the A64-encoding atom `ThisInstrA64` (IsaWitness.Std.UserView.ThisInstrA64,
    # non-Core): established by every user step (`userStep_thisInstrA64`: the fetch in scope returns __A64 and
    # __SetThisInstrDetails writes it), GB10 witness `IsaWitness.Chip.GB10.gb10_thisInstrA64_inhabited`; E5 with
    # the atom gives IL = 1, so `from_32 || il == 1` holds.
    ("AArch64_ExceptionClass", "sail-inputs/03-v8_base.sail:9194.30-9194.31"):
        "IsaWitness.Std.UserView.exceptionClassLowerA64",
    # (row 613) on a matched GB10 no level implements AArch32: ELStateUsingAArch32 returns false for every level and
    # security state, so its `known` assertion never fires (chip lemma, no caller fact left)
    ("ELStateUsingAArch32", "sail-inputs/03-v8_base.sail:3453.16-3453.17"):
        "IsaWitness.Chip.GB10.census_gb10_elState",
}


# Reviewed caller sets and elaborated model body fingerprints from ModelErrorCensus.lean.
# A missing or changed receipt leaves these rows on verify until the call evidence is reviewed.
PROFILING_CALLERS = Path("census/profiling-callers.tsv")
PROFILING_CALLER_RECEIPTS = {
    "pmu": (("PMUEvent__2", "CountPMUEvents", "PMUOverflowCondition", "GetNumEventCounters",
             "AArch64_GetNumEventCountersAccessible"),
        "1d1b7cfc6b130bb1354a695c1c23996b10740a0674952dcb3865a699df546712"),
    "spe": (("SPEBranch", "SPEBranch__1"),
        "30fab3a5b05b86a86592f5186957cdadd3c6a2c43c17ea8cb873687477732642"),
    "vl": (("CurrentNSVL_read", "CurrentSVL_read", "CurrentVL_read", "ImplementedSVEVectorLength",
            "ImplementedSMEVectorLength", "__ArmCertRequireVectorLength", "MaybeZeroSVEUppers",
            "FloorPow2", "IsPow2", "CeilPow2"),
        "120176de50c177197103ab433a3188ff740ea33c0419a7fd3b7787ba60870832"),
}
CENSUS = "IsaWitness.Std.Census."
LENGTH = "IsaWitness.Std.SimdLength."
PROFILING_EVIDENCE = {
    "PMUEvent__2": ("pmu", "CALLER",
        "PMUEvent__1 and AArch64_PMUSwIncrement iterate over the ambient or accessible event count; "
        "AArch64/AArch32_IncrementEventCounter guard the chain index with the ambient event count",
        (CENSUS + "event_index_assert", CENSUS + "event_counter_bounds",
         CENSUS + "accessible_event_counter_bounds", CENSUS + "pmu_loop_index_bounds",
         CENSUS + "pmu_chain_index_bounds")),
    "CountPMUEvents": ("pmu", "CALLER",
        "the event-index arms exclude the cycle and instruction IDs; the initial assertion bounds the "
        "remaining Nat index by GetNumEventCounters",
        (CENSUS + "countPmu_event_index_bounds", CENSUS + "event_index_assert")),
    "PMUOverflowCondition": ("pmu", "CALLER",
        "the assertions are inside the event-counter loop bounded by GetNumEventCounters",
        (CENSUS + "event_counter_bounds", CENSUS + "pmu_loop_index_bounds", CENSUS + "event_index_assert")),
    "SPEBranch__1": ("spe", "CALLER",
        "SPEISB and BranchNotTaken pass a 64-bit PC; BranchTo checks the operand width before calling SPEBranch",
        (CENSUS + "spe_branch_target_width", CENSUS + "spe_target_assert")),
    "ImplementedSVEVectorLength": ("vl", "READY",
        "CurrentNSVL_read supplies (LEN + 1) * 128 from the ZCR fields; implementationParameters supplies the maximum",
        (LENGTH + "implementedNonStreaming_run", CENSUS + "currentNSVL_valid")),
    "ImplementedSMEVectorLength": ("vl", "READY",
        "CurrentSVL_read supplies (LEN + 1) * 128 from the SMCR fields under HaveSME; "
        "implementationParameters supplies the maximum",
        (LENGTH + "implementedStreaming_run", CENSUS + "currentSVL_valid")),
    "__ArmCertRequireVectorLength": ("vl", "CALLER",
        "all three current-length callers produce one of the five supported lengths",
        (LENGTH + "require_run", CENSUS + "currentNSVL_valid", CENSUS + "currentSVL_valid",
         CENSUS + "currentVL_valid")),
    "MaybeZeroSVEUppers": ("vl", "READY",
        "the ZA loop runs under HaveSME, so implementationParameters bounds MaxImplementedSVL; "
        "the index lies between the accessible and implemented byte counts",
        (CENSUS + "za_upper_index_bounds", LENGTH + "maximumStreaming_run")),
    "FloorPow2": ("vl", "CALLER",
        "the call closure reaches FloorPow2 through IsPow2 or CeilPow2 only inside the two proved vector-length routines",
        (LENGTH + "implementedNonStreaming_run", LENGTH + "implementedStreaming_run",
         CENSUS + "currentNSVL_valid", CENSUS + "currentSVL_valid")),
}


def profiling_caller_evidence():
    if not PROFILING_CALLERS.exists():
        return {}
    rows = PROFILING_CALLERS.read_text().splitlines()[1:]
    checked = set()
    for group, (targets, expected) in PROFILING_CALLER_RECEIPTS.items():
        receipt = "\n".join(row for row in rows if row.split("\t", 1)[0] in targets)
        if hashlib.sha256(receipt.encode()).hexdigest() == expected:
            checked.add(group)
    return {
        fn: (cls, detail + "; census/profiling-callers.tsv", "scope:" + "+".join(theorems))
        for fn, (group, cls, detail, theorems) in PROFILING_EVIDENCE.items() if group in checked
    }


PROFILING_GUARDS = Path("census/profiling-guards.tsv")
GB10_PROFILING_GUARDS = {
    "AltPARTIDspace": ("HaveRME", "gb10_haveRme_off",
        "GenMPAMatEL reaches AltPARTIDspace only under HaveRME, which is false on GB10"),
    "UpdateBranchRecordBuffer": ("HaveBRBExt", "gb10_haveBrbExt_off",
        "branch recording requires HaveBRBExt (false on GB10), or runs through BRB injection, "
        "which traps at EL0"),
}


def profiling_guard_evidence():
    if not PROFILING_GUARDS.exists():
        return {}
    rows = list(csv.DictReader(PROFILING_GUARDS.open(), delimiter="\t"))
    out = {}
    for fn, (guard, theorem, detail) in GB10_PROFILING_GUARDS.items():
        sites = [r for r in rows if r["target"] == fn]
        if sites and all(r["guarded"] == "true" and r["guard"] == guard for r in sites):
            out[fn] = ("FEATURE-OFF", detail + "; census/profiling-guards.tsv",
                       "scan:guard+IsaWitness.Chip.GB10." + theorem)
    return out


# CALLER / FEATURE-OFF rows whose function the guard scanner (tools/census/GuardScan.lean) finds guarded at every
# call site, locally or through callers that are themselves only reached under the guard: basis "scan:guard".
GUARD_SCAN = Path("census/guard-scan.tsv")
PARAM_CHECK = Path("census/param-check.tsv")
TRANSLATE_ONLY = Path("census/translate-only.tsv")
# (v2.5) Translate.Proof.translateEquiv: AArch64_TranslateAddress never ends in an error for an access in InScope
# (EL0, AArch64, GPR or instruction-fetch access, debug quiet, no SPE sample in flight, descriptors in memory). A site
# in a function the census roots reach only through it (tools/census/TranslateOnly.lean; AT instructions excluded as
# DEAD-EL0) cannot fire for such an access. Other access types (SIMD, tag, DC ZVA, ...) are not covered.
TRANSLATE_BASIS = "scope:IsaWitness.Std.Translate.Proof.translateEquiv(GPR/IFETCH)"


COVERED_ONLY = Path("census/covered-only.tsv")
# (v2.5) Covered roots (tools/census/CoveredOnly.lean): a site in a function the census roots reach only through
# covered roots cannot fire for a call in the scope of each covering theorem. Each scope is the theorem's own premises.
COVER_BASIS = {
    "loadGPR": "IsaWitness.Std.Mem.Store.loadGPR_holds(Mem_read: GPR load, aligned, n<=16, little-endian, not exclusive)",
    "storeGPR": "IsaWitness.Std.Mem.Store.storeGPRAligned_holds+storeGPRUnalignedQ_holds(Mem_set__2: GPR store, "
                "n<=16, little-endian, not a pair)",
    "storeSingle": "IsaWitness.Std.Mem.Store.storeSingle_holds(AArch64_MemSingle_set__1: GPR store)",
    "translate": "IsaWitness.Std.Translate.Proof.translateEquiv(GPR/IFETCH)",
    "singleLoad": "IsaWitness.Std.Mem.Store.singleLoad_holds(AArch64_MemSingle_read__1: GPR load)",
    "memRead2": "IsaWitness.Std.Mem.Store.memRead2_plan(Mem_read__2: GPR or ASIMD data load under MemRead2Plan premises)",
    "pmuQuiet": "IsaWitness.Std.Debug.Off.pmu_quiet(PMUEvent: Off + UserCtx)",
    "speBranchQuiet": "IsaWitness.Std.Debug.Off.speBranch_quiet(SPEBranch: Off)",
    "brbeQuiet": "IsaWitness.Std.Debug.Off.brbe_quiet(BRBEBranch: Off)",
    "speOff": "IsaWitness.Std.Debug.Off.speOff(StatisticalProfilingEnabled answers false: Off)",
    "abortHandoff": "IsaWitness.Std.Exception.abort_handoff(AArch64_Abort up to the AArch64_TakeException hand-off: "
                    "UserCtx, TranslationFaultShape, FEAT_NV2 off [GB10])",
    "abortSyndrome": "IsaWitness.Std.Exception.abortSyndrome_runs(AArch64_AbortSyndrome: UserCtx, TranslationFaultShape)",
}


# (v2.5) Dead roots of tools/census/CoveredOnly.lean: label -> (root functions, evidence). A guard label holds only
# if census/guard-scan.tsv finds every call of each root under the guard (verdict GUARDED); the GB10 profile has the
# guarded feature off. A function reached only through covered and dead roots, with any dead label failing its
# check, stays open.
DEAD_ROOTS = {
    "rmeOff": (["GranuleProtectionCheck"], "HaveRME",
               "dead:GranuleProtectionCheck called only under HaveRME (census/guard-scan.tsv) + "
               "IsaWitness.Chip.GB10.gb10_no_rme(FEAT_RME off)"),
    "mte2Off": (["AArch64_AccessIsTagChecked", "AArch64_TagCheckFault"], "HaveMTE2Ext",
                "dead:tag checking called only under HaveMTE2Ext (census/guard-scan.tsv) + "
                "IsaWitness.Chip.GB10.gb10_no_mte2(FEAT_MTE2 off)"),
    "a32": (["AArch32_FaultSyndrome", "AArch32_CommonFaultStatus", "AArch32_Abort", "AArch32_TakeDataAbortException", "AArch32_TakePrefetchAbortException", "AArch32_AbortSyndrome", "AArch32_TakeVirtualSErrorException", "AArch32_ReportDataAbort"], "UsingAArch32",
            "dead:AArch32 fault reporting called only under UsingAArch32 / ELUsingAArch32 (census/guard-scan.tsv), "
            "false under UserReady.aarch64 + noAArch32Above"),
}


def covered_only():
    if not COVERED_ONLY.exists():
        return {}
    guarded = guarded_fns()
    ok = {l for l, (fs, g, _) in DEAD_ROOTS.items() if g is None or all(f in guarded for f in fs)}
    out = {}
    for l in COVERED_ONLY.open().readlines()[1:]:
        parts = l.rstrip("\n").split("\t")
        if len(parts) == 2 and parts[0]:
            ls = parts[1].split(",")
            if all(x in COVER_BASIS or x in ok for x in ls):
                out[parts[0]] = ls
    return out


# (v2.5) FaultScan (tools/census/GuardScan.lean, census/fault-scan.tsv): the helpers asserting `statuscode !=
# Fault_None` on their argument. A (function, position) pair is nn when every call passes a Fault other than
# Fault_None there (an IsFault / IsFault__2 / != Fault_None test on the path, a record built with another literal, a
# result of a function with an nn theorem), passes on a parameter of an nn pair, or lies in a covered-only caller
# (inside a covered theorem's scope no model error occurs).
FAULT_SCAN = Path("census/fault-scan.tsv")
FAULT_TARGETS = {"IsExternalAbort", "IsSecondStage", "IsExternalSyncAbort", "IsDebugException"}
FAULT_THEOREMS = ["IsaWitness.Std.Census.getPendingPhysicalSError_nn"]


def fault_scan(covered):
    """Targets whose argument is nn at every call, with the covered labels the proof uses."""
    if not FAULT_SCAN.exists():
        return {}
    sites = {}
    for r in csv.DictReader(FAULT_SCAN.open(), delimiter="\t"):
        sites.setdefault((r["callee"], int(r["pos"])), []).append((r["caller"], r["kind"]))
    nn = set(sites)
    changed = True
    while changed:
        changed = False
        for key in sorted(nn):
            f = key[0]
            ok = f in covered or all(
                c != "-" and (c in covered or kd == "nn"
                              or (kd.startswith("param:") and (c, int(kd[6:])) in nn))
                for c, kd in sites[key])
            if not ok:
                nn.discard(key)
                changed = True
    out = {}
    for t in FAULT_TARGETS:
        if (t, 0) not in nn:
            continue
        # the covered labels used: covered pairs and covered callers reachable from the target through nn pairs
        labels, seen, todo = set(), set(), [(t, 0)]
        while todo:
            key = todo.pop()
            if key in seen:
                continue
            seen.add(key)
            if key[0] in covered:
                labels.update(covered[key[0]])
                continue
            for c, kd in sites[key]:
                if c in covered:
                    labels.update(covered[c])
                elif kd.startswith("param:"):
                    todo.append((c, int(kd[6:])))
        out[t] = sorted(labels)
    return out


# (v2.5) PavScan (tools/census/GuardScan.lean, census/pav-scan.tsv): PFAR_set asserts HavePFAR || (HaveRME && EL3),
# both off on GB10, so its calls must be dead. One call is under HavePFAR || HaveRME; the other in
# AArch64_ReportException is under `except.pavalid`, and every exception record reaching it has pavalid = false, or
# is built only on a path under HavePFAR / HaveRME (`+dead:G`). No covered-caller shortcut: the call runs after the
# AArch64_TakeException hand-off.
PAV_SCAN = Path("census/pav-scan.tsv")
GB10_OFF = {"HavePFAR": "IsaWitness.Chip.GB10.Data(FEAT_PFAR => some false)",
            "HaveRME": "IsaWitness.Chip.GB10.gb10_no_rme(FEAT_RME off)"}


def pav_scan():
    """The GB10-off guards PFAR_set's deadness uses, or None if a call is not shown dead."""
    if not PAV_SCAN.exists():
        return None
    sites, pfar = {}, []
    for r in csv.DictReader(PAV_SCAN.open(), delimiter="\t"):
        if r["callee"] == "PFAR_set":
            pfar.append((r["caller"], r["kind"].removeprefix("facts:").split(",")))
        else:
            sites.setdefault((r["callee"], int(r["pos"])), []).append((r["caller"], r["kind"]))

    def parse(kd):
        base, _, d = kd.partition("+dead:")
        return base, set(d.split(",")) - {""}
    nn = set(sites)
    changed = True
    while changed:
        changed = False
        for key in sorted(nn):
            ok = all(c != "-" and (parse(kd)[1] <= set(GB10_OFF)) and (
                parse(kd)[0] == "nn" or (parse(kd)[0].startswith("param:") and (c, int(parse(kd)[0][6:])) in nn))
                for c, kd in sites[key])
            if not ok:
                nn.discard(key)
                changed = True
    used = set()
    for key in nn:
        for _, kd in sites[key]:
            used |= parse(kd)[1]
    if not pfar:
        return None
    for caller, facts in pfar:
        if any(g in GB10_OFF for g in facts):
            used |= {g for g in facts if g in GB10_OFF}
        elif "HavePFAR|HaveRME" in facts:
            used |= {"HavePFAR", "HaveRME"}
        elif any(f.startswith("pv@nnparam:") and (caller, int(f[len("pv@nnparam:"):])) in nn for f in facts):
            pass
        else:
            return None
    return sorted(used)


# (v2.5) ElScan (tools/census/GuardScan.lean, census/el-scan.tsv): ELR_set__1 asserts PSTATE.EL != EL0. In
# AArch64_TakeException it follows PSTATE.EL := target_el (`ELis:@nnparam:0`), and every target level reaching
# AArch64_TakeException is EL1..EL3: a literal, PSTATE.EL under a test that it is not EL0 with no PSTATE write
# between, a parameter under such a test or a `target > PSTATE.EL` assertion, or a function returning one. A caller
# GuardScan finds guarded by a feature GB10 does not implement is dead. The Debug-state callers (DCPSInstruction,
# AArch64_TakeExceptionInDebugState) are reached only when Halted.
EL_SCAN = Path("census/el-scan.tsv")
EL_DEAD = {"EXLOCKException": ("HaveGCS", "IsaWitness.Chip.GB10.gb10_no_gcs(FEAT_GCS off)"),
           "CheckST64BVEnabled": ("HaveFeatLS64_V", "IsaWitness.Chip.GB10.Data(FEAT_LS64_V => some false)"),
           "CheckST64BV0Enabled": ("HaveFeatLS64_ACCDATA",
                                   "IsaWitness.Chip.GB10.Data(FEAT_LS64_ACCDATA => some false)")}
EL_HALTED = {"DCPSInstruction", "AArch64_TakeExceptionInDebugState"}
HALTED_BASIS = "QUIET:Halted(Debug state needs external debug; census class QUIET)"


EL2_SCAN = Path("census/el2-scan.tsv")


def el2_note():
    """(v2.6) The El2Scan verdict for row 591: the step invariant PSTATE.EL = EL2 -> EL2Enabled (GuardScan)."""
    if not EL2_SCAN.exists():
        return ""
    rows = list(csv.DictReader(EL2_SCAN.open(), delimiter="\t"))
    verdict = next((r["status"] for r in rows if r["callee"] == "verdict"), "OPEN")
    opened = sorted({f"{r['callee']}<-{r['caller']}" for r in rows if r["status"] == "OPEN" and r["callee"] != "verdict"})
    if verdict == "ROUTED":
        return "; census/el2-scan.tsv: ROUTED"
    return f"; census/el2-scan.tsv: {len(opened)} open ({', '.join(opened)})"


def el_scan():
    """The citations ELR_set__1's closure uses, or None."""
    if not EL_SCAN.exists():
        return None
    gs = {}
    if GUARD_SCAN.exists():
        for g in csv.DictReader(GUARD_SCAN.open(), delimiter="\t"):
            gs[g["target"]] = (g["guards"], g["verdict"])
    sites, elr = {}, []
    for r in csv.DictReader(EL_SCAN.open(), delimiter="\t"):
        if r["callee"] == "ELR_set__1":
            elr.append((r["caller"], r["kind"].removeprefix("facts:").split(",")))
        else:
            sites.setdefault((r["callee"], int(r["pos"])), []).append((r["caller"], r["kind"]))
    cites = set()

    def dead_caller(c):
        if c in EL_DEAD and gs.get(c) == (EL_DEAD[c][0], "GUARDED"):
            return EL_DEAD[c][1]
        return None

    def parse(kd):
        base, _, d = kd.partition("+dead:")
        return base, set(d.split(",")) - {""}
    nn = set(sites)
    changed = True
    while changed:
        changed = False
        for key in sorted(nn):
            ok = all(c != "-" and (dead_caller(c) or (parse(kd)[1] <= set(GB10_OFF) and (
                parse(kd)[0] == "nn" or (parse(kd)[0].startswith("param:") and (c, int(parse(kd)[0][6:])) in nn))))
                for c, kd in sites[key])
            if not ok:
                nn.discard(key)
                changed = True
    if ("AArch64_TakeException", 0) not in nn:
        return None
    for key in nn:
        for c, kd in sites[key]:
            if dead_caller(c):
                cites.add(dead_caller(c))
            else:
                cites |= {GB10_OFF[g] for g in parse(kd)[1]}
    for caller, facts in elr:
        if caller in EL_HALTED and gs.get(caller) == ("Halted", "GUARDED"):
            cites.add(HALTED_BASIS)
        elif "ELnz" in facts or "ELis:@nnret" in facts:
            pass
        elif any(f.startswith("ELis:@nnparam:") and (caller, int(f[len("ELis:@nnparam:"):])) in nn for f in facts):
            pass
        else:
            return None
    return sorted(cites)


def translate_only():
    if not TRANSLATE_ONLY.exists():
        return set()
    return {l.strip() for l in TRANSLATE_ONLY.open().readlines()[1:] if l.strip()}


def parameter_verdicts(receipt):
    verdicts = {}
    if receipt.exists():
        with receipt.open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                if r.get("msg") and r.get("verdict"):
                    verdicts.setdefault((r["fn"], r["msg"]), []).append(r["verdict"])
    return verdicts


def param_checked(verdicts):
    """Sites whose caller checks pass or have an established feature cut."""
    return {k for k, vs in verdicts.items() if "PASS" in vs and all(v in ("PASS", "FEATURE-OFF") for v in vs)}


def guarded_fns():
    if not GUARD_SCAN.exists():
        return set()
    return {g["target"] for g in csv.DictReader(GUARD_SCAN.open(), delimiter="\t") if g["verdict"] == "GUARDED"}


def assertion_guards():
    receipt = Path("census/assert-guard.tsv")
    if not receipt.exists():
        return set()
    with receipt.open() as f:
        return {(r["fn"], r["msg"], r["guard"]) for r in csv.DictReader(f, delimiter="\t")
                if r["verdict"] == "GUARDED"}


STATUS_WIDTH_SITES = {
    ("GetPSRFromPSTATE", "sail-inputs/03-v8_base.sail:7678.22-7678.23"),
    ("GetPSRFromPSTATE", "sail-inputs/03-v8_base.sail:7680.22-7680.23"),
    ("SPSR_set", "sail-inputs/03-v8_base.sail:9844.22-9844.23"),
}


def status_register_checked(verdict):
    receipt = Path("census/status-register-guard.tsv")
    if not receipt.exists():
        return set()
    with receipt.open() as f:
        return {r["fn"] for r in csv.DictReader(f, delimiter="\t") if r["verdict"] == verdict}


def integer_choice_bounds():
    receipt = Path("census/integer-choice-bounds.tsv")
    if not receipt.exists():
        return False
    with receipt.open() as f:
        types = [r["bounds"] for r in csv.DictReader(f, delimiter="\t")]
    return bool(types) and set(types) <= {"LITERAL", "BREAKPOINTS", "CONTEXT", "PMU"}


def selector_bounds_checked():
    receipt = Path("census/selector-bounds.tsv")
    if not receipt.exists():
        return False
    with receipt.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    parents = {r["caller"].removeprefix("ArmFull.Functions.") for r in rows if r["check"] == "selector"}
    widths = [r for r in rows if r["check"] == "width"]
    return (parents == {"C27bMAIR", "C27bConstrainBP", "C27bConstrainControl", "ConstrainUnpredictableBits"}
            and bool(widths) and all(r["verdict"] == "PASS" for r in rows))


def alignment_bounds_checked():
    receipt = Path("census/alignment-param-check.tsv")
    if not receipt.exists():
        return False
    with receipt.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    edge_targets = {r["fn"] for r in rows if r["msg"] == "edge"}
    width_targets = {r["fn"] for r in rows if r["msg"] == "sail-inputs/03-v8_base.sail:22745.28-22745.29"}
    scoped_root = any(r["msg"] == "root" and r["caller"].endswith("ArmFull.Functions.Mem_set")
                      and r["detail"] == "WriteCallPlan" for r in rows)
    return (edge_targets == {"AllInAlignedQuantity", "AArch64_UnalignedAccessFaults", "Mem_read__2",
                             "MemLoad64B", "MemStore64B", "MemStore64BWithRet"}
            and width_targets == {"Mem_set", "Mem_set__1", "Mem_set__2", "AArch64_ExclusiveMonitorsPass",
                                  "AArch64_SetExclusiveMonitors"}
            and scoped_root and all(r["verdict"] == "PASS" for r in rows))


def transaction_guarded_fns():
    receipt = Path("census/transaction-guard.tsv")
    if not receipt.exists():
        return set()
    with receipt.open() as f:
        return {r["fn"] for r in csv.DictReader(f, delimiter="\t")
                if r["verdict"] == "GUARDED" and r["guard"] == "HaveTME"}


def main():
    rows = list(csv.DictReader(SITES.open(), delimiter="\t"))
    guarded = guarded_fns()
    checked = param_checked(parameter_verdicts(PARAM_CHECK))
    signer_verdicts = parameter_verdicts(Path("census/signer-param-check.tsv"))
    signer_checked = param_checked(signer_verdicts)
    transaction_guarded = transaction_guarded_fns()
    asserted_under = assertion_guards()
    width_checked = status_register_checked("A64_WIDTH")
    mode_checked = status_register_checked("A64_MODE")
    choices_checked = integer_choice_bounds()
    selector_checked = selector_bounds_checked()
    alignment_checked = alignment_bounds_checked()
    via_translate = translate_only()
    via_covered = covered_only()
    via_fault = fault_scan(via_covered)
    via_pav = pav_scan()
    via_profiling = profiling_caller_evidence() | profiling_guard_evidence()
    via_el = el_scan()
    picks = load_picks()
    out = []
    for r in rows:
        c = classify(r) or draw_check(r, picks)
        lemma = LEMMAS.get((r["fn"], r["msg"]))
        if c[1].startswith("bottom_PAC_bit = 64 - TxSZ"):
            lemma = "IsaWitness.Std.Census.pac_bottom_sub_one_bounds"
        elif r["fn"] == "FloorPow2" and c[1].startswith("one iteration per bit"):
            lemma = "IsaWitness.Std.Census.floorPow2_loop_terminates_model"
            c = (c[0], "loop exits within fuel for 0 < x < 2^20 (callers pass vector lengths)", c[2])
        elif r["fn"] in ("ImpDefBool", "ImpDefInt", "ImpDefBits") and c[2] == "verify":
            lemma = {"ImpDefBool": "IsaWitness.Std.Census.impDefBool_total",
                     "ImpDefInt": "IsaWitness.Std.Census.impDefInt_total",
                     "ImpDefBits": "IsaWitness.Std.Census.impDefBits_total"}[r["fn"]]
            c = (c[0], c[1] + "; names with model-code entries: entry equations in Census.ImpDef", c[2])
        elif r["fn"] == "ELStateUsingAArch32" and lemma and c[2] == "verify":
            c = ("FEATURE-OFF", "no AArch32 at any level on GB10 (MatchesChipFull gb10): the call returns false for "
                 "every level and security state, the known assertion holds", c[2])
        elif r["fn"] == "BranchEncCycleCount" and c[2] == "verify":
            lemma = "IsaWitness.Std.Census.branchEncCycleCount_loop_terminates"
        elif c[1].startswith("guard tbi && bottom_PAC_bit"):
            lemma = "IsaWitness.Std.Census.pac_bottom_tbi_bounds"
        if c[0] == "PARAM" and (r["fn"], r["msg"]) in checked:
            c = (c[0], "decode fields / arguments only; holds for every decode reaching it (census/param-check.tsv)",
                 "param-check")
        if not lemma and c[2] == "verify" and r["fn"] in via_profiling:
            c = via_profiling[r["fn"]]
        if c[0] == "PARAM" and c[2] == "verify" and r["tier"] == "A":
            key = (r["fn"], r["msg"])
            detail = "Tier A signer decoders, their schema calls and the cycle hook (census/signer-param-check.tsv)"
            if r["fn"] in {"X_read", "X_set"} and key in signer_checked:
                c = (c[0], "all caller bounds hold in " + detail, "scope:signer-param-check")
            elif (r["fn"] == "V_set" and transaction_guarded == {"FFR_set", "P_set", "Z_set"} and
                  signer_verdicts.get(key) == ["FEATURE-OFF"]):
                c = ("FEATURE-OFF", "only reached through a guarded transaction path in " + detail,
                     "scope:signer-param-check+IsaWitness.Chip.GB10.gb10_no_tme")
        if not lemma and c[2] == "verify" and r["fn"] in via_translate:
            c = (c[0], c[1] + " (reached only through AArch64_TranslateAddress)", TRANSLATE_BASIS)
        elif not lemma and c[2] == "verify" and r["fn"] in via_covered:
            ls = via_covered[r["fn"]]
            cov = [l for l in ls if l in COVER_BASIS]
            dead = [l for l in ls if l in DEAD_ROOTS]
            if cov:
                c = (c[0], c[1] + " (reached only through proved entry points: " + ", ".join(ls) + ")",
                     "scope:" + "+".join(COVER_BASIS[l].removeprefix("scope:") for l in cov)
                     + "".join("+" + DEAD_ROOTS[l][2] for l in dead))
            else:
                c = (c[0], c[1] + " (reached only through dead roots: " + ", ".join(ls) + ")",
                     "+".join(DEAD_ROOTS[l][2] for l in dead))
        if not lemma and c[2] == "verify" and r["fn"] in via_fault:
            ls = via_fault[r["fn"]]
            cov = [l for l in ls if l in COVER_BASIS]
            dead = [l for l in ls if l in DEAD_ROOTS]
            c = (c[0], c[1] + " (every call passes a Fault other than Fault_None: census/fault-scan.tsv; covered callers: "
                 + ", ".join(ls) + ")",
                 "scan:fault(" + "+".join(FAULT_THEOREMS) + ")"
                 + "".join("+" + COVER_BASIS[l].removeprefix("scope:") for l in cov)
                 + "".join("+" + DEAD_ROOTS[l][2] for l in dead))
        if not lemma and c[2] == "verify" and r["fn"] == "ELR_set__1" and via_el is not None:
            c = (c[0], c[1] + "; every target level reaching AArch64_TakeException is EL1..EL3 (census/el-scan.tsv)",
                 "scan:el" + "".join("+" + x for x in via_el))
        if not lemma and c[2] == "verify" and r["fn"] == "PFAR_set" and via_pav is not None:
            c = ("FEATURE-OFF", c[1] + "; every call is dead on GB10: under HavePFAR || HaveRME, or under a pavalid that "
                 "every reaching exception record has false off FEAT_PFAR / FEAT_RME (census/pav-scan.tsv)",
                 "scan:pav+" + "+".join(GB10_OFF[g] for g in via_pav))
        if (not lemma and c[2] == "verify" and alignment_checked and r["fn"] == "AllInAlignedQuantity" and
                r["msg"] == "sail-inputs/03-v8_base.sail:22745.28-22745.29"):
            c = (c[0], "all inventoried calls have width at most 16 or take the LS64 early return; "
                 "the synthetic Mem_set root uses the existing WriteCallPlan width domain",
                 "scan:alignment-param-check+IsaWitness.Std.Census.allInAlignedQuantity_run"
                 "+IsaWitness.Std.Census.unalignedAccessFaults_ls64+IsaWitness.Std.Census.ls64Descriptor_flag"
                 "+IsaWitness.Std.Mem.Store.writeCallPlan_holds")
        if (not lemma and c[2] == "verify" and selector_checked and r["fn"] == "C27bSelect" and
                r["msg"] == "sail-inputs/27-armcert_c27b.sail:70.21-70.22"):
            c = (c[0], "every compiled caller builds a mask with an allowed value before calling C27bSelect",
                 "scan:selector-bounds+IsaWitness.Std.Census.mairMask_selects"
                 "+IsaWitness.Std.Census.bpMask_selects+IsaWitness.Std.Census.controlMask_selects"
                 "+IsaWitness.Std.Census.simpleMask_selects")
        if (not lemma and c[2] == "verify" and choices_checked and r["fn"] == "ConstrainUnpredictableInteger" and
                r["msg"] == "sail-inputs/27-armcert_c27b.sail:424.22-424.23"):
            c = (c[0], "all compiled intervals are literal or use verified breakpoint, context or PMU bounds",
                 "scan:integer-choice-bounds+IsaWitness.Std.Census.breakpointCount_lower"
                 "+IsaWitness.Std.Census.contextCompareRange_ordered"
                 "+IsaWitness.Std.Census.event_counter_bounds(PmuCountersWellFormed)")
        if not lemma and c[2] == "verify" and r["fn"] in width_checked and (r["fn"], r["msg"]) in STATUS_WIDTH_SITES:
            c = (c[0], "all calls use the 64-bit form in A64 non-halted execution",
                 "scan:status-register-guard+UserReady.aarch64+noAArch32Above+QUIET:Halted")
        if (not lemma and c[2] == "verify" and r["fn"] == "SPSR_set" and r["fn"] in mode_checked and
                (r["fn"], r["msg"], "UsingAArch32") in asserted_under):
            c = (c[0], "A64 exception entry sets and preserves PSTATE.nRW = 0 before the SPSR write",
                 "scan:status-register-guard+assert-guard+UserReady.aarch64+noAArch32Above+QUIET:Halted")
        if not lemma and c[2] == "verify" and (r["fn"], r["msg"], "HaveGCS") in asserted_under:
            c = ("FEATURE-OFF", "assertion reached only under HaveGCS",
                 "scan:assert-guard+IsaWitness.Chip.GB10.gb10_no_gcs")
        if not lemma and c[2] == "verify" and r["fn"] in transaction_guarded & {"FFR_set", "P_set", "Z_set"}:
            c = ("FEATURE-OFF", "all census paths enter a transaction failure function under HaveTME",
                 "scan:transaction-guard+IsaWitness.Chip.GB10.gb10_no_tme")
        if not lemma and c[2] == "verify" and c[0] in ("CALLER", "FEATURE-OFF") and r["fn"] in guarded:
            c = (c[0], c[1] + " (every call site guarded: census/guard-scan.tsv)", "scan:guard")
        # (row 591, boss: option C) the clean-entry scan receipt; the row stays on verify until exception entry is shown
        # to keep PSTATE.EL = EL2 -> EL2Enabled (obligation folded into L1 #6)
        if r["fn"] == "SecurityStateAtEL" and c[2] == "verify" and GUARD_SCAN.exists():
            ss = [g for g in csv.DictReader(GUARD_SCAN.open(), delimiter="\t") if g["target"] == "SecurityStateAtEL"]
            if ss:
                ok = [g for g in ss if g["locally_guarded"] == "true" or g["caller_safe"] == "true"]
                rest = sorted({g["caller"].replace("ArmFull.Functions.", "") for g in ss} -
                              {g["caller"].replace("ArmFull.Functions.", "") for g in ok})
                c = (c[0], f"{len(ok)}/{len(ss)} call sites ok in census/guard-scan.tsv (literal level, EL2Enabled, "
                     f"current level from a clean-entry function, guarded forwarder); open: {', '.join(rest)}: "
                     "reachable after a PSTATE write in the step (exception entry among them), OBLIGATION every PSTATE "
                     "write keeps PSTATE.EL = EL2 -> EL2Enabled, i.e. exception entry routes to EL2 only under "
                     "EL2Enabled (L1 #6)" + el2_note(), c[2])
                # (v2.11) the obligation is discharged when El2Scan routes every exception entry: every EL2 target
                # reaching AArch64_TakeException is EL2 only under EL2Enabled (or the current level), so the step keeps
                # PSTATE.EL = EL2 -> EL2Enabled and the remaining callers see a level SecurityStateAtEL accepts
                if el2_note() == "; census/el2-scan.tsv: ROUTED":
                    c = (c[0], c[1] + " (obligation discharged: every exception entry is ROUTED)",
                         "scan:guard+el2-scan(ROUTED: PSTATE.EL = EL2 -> EL2Enabled across the step)")
        if lemma and c[2] == "verify":
            c = (c[0], c[1] + " (leaf level 0..3 at the caller)" if r["fn"] == "StageOA" else c[1], "lemma:" + lemma)
        out.append({"id": r["id"], "fn": r["fn"], "kind": r["kind"], "tier": r["tier"], "groups": r["groups"],
                    "msg": r["msg"], "class": c[0], "detail": c[1], "basis": c[2]})
    with OUT.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(out[0].keys()), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(out)
    used = {}
    for o in out:
        if o["class"] == "ATOM":
            used.setdefault(o["detail"], []).append(o)
    with ATOMS_OUT.open("w") as f:
        f.write("atom\tsites\tfunctions\tbest_tier\tmeaning\n")
        for a, desc in ATOMS.items():
            s = used.get(a, [])
            fns = sorted({o["fn"] for o in s})
            tiers = sorted({o["tier"] for o in s}) or ["-"]
            f.write(f"{a}\t{len(s)}\t{','.join(fns)}\t{tiers[0]}\t{desc}\n")
    unknown = sorted(set(used) - set(ATOMS))
    from collections import Counter
    cnt = Counter(o["class"] for o in out)
    print(" ".join(f"{k}={v}" for k, v in sorted(cnt.items())), f"total={len(out)}")
    print("basis:", dict(Counter(o["basis"] for o in out)))
    unc = [o for o in out if o["class"] == "UNCLASSIFIED"]
    if unc or unknown:
        print("UNCLASSIFIED:", sorted({o["fn"] for o in unc}), "unknown atoms:", unknown)
        sys.exit(1)


if __name__ == "__main__":
    main()
