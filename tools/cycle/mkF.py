"""Generate Cycle [F] draft modules from l4-fidelity's refset (verbatim-extracted text).
Usage: mkF.py OUTDIR   (writes OUTDIR/IsaWitness/Cycle/*.lean and OUTDIR/imports.txt)"""
import os, re, sys
RS = os.path.expanduser("~/fleet/sprint/rewrite/statements-refset-v2/")
OLD = os.path.expanduser("~/fleet/sprint/launch-1/v10cold/")
OUT = sys.argv[1]
TREE = "IsaWitness.Cycle.Interface"   # D644: Cycle [F] lives under .Interface (layout only; Lean namespaces unchanged)
PREFIX = sys.argv[2] if len(sys.argv) > 2 else TREE
PRE = {}
HDR = re.compile(r"^-- ===== (\S+) \(namespace (\S+)\) =====$")
def sections(fn):
    cur = None; out = []
    for l in open(RS + fn).read().split("\n"):
        m = HDR.match(l)
        if m: cur = [m.group(1), m.group(2), []]; out.append(cur); continue
        if cur: cur[2].append(l)
    return out
STMT = {n: n + "_stmt" for n in ["s5_endOfInstruction", "s7_classify_sound", "s7_classify_complete", "s7_classify_decode_agrees"]}
def topo(parts):
    """Reorder (namespace-wrapped) section chunks so each declaration follows those it names."""
    chunks = []
    for part in parts:
        head, rest = part.split("\n\n", 1)
        ns = re.search(r"^namespace (\S+)$", head, re.M).group(1)
        body = rest.rsplit(f"\n\nend {ns}", 1)[0]
        cur = []
        for blk in re.split(r"\n(?=/--|(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev|inductive) )", body):
            cur.append(blk)
        # merge doc blocks with the following decl
        decls = []; pend = ""
        for b in cur:
            if b.startswith("/--") and not re.search(r"^(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev|inductive) ", b, re.M):
                pend += b + "\n"; continue
            decls.append((head, ns, pend + b)); pend = ""
        chunks += decls
    names = {}
    for i, (h, ns, b) in enumerate(chunks):
        m = re.search(r"^(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev|inductive) (\S+)", b, re.M)
        if m: names[m.group(1)] = i
    tok = re.compile(r"[A-Za-z_][\w']*")
    deps = {i: {names[t] for t in tok.findall(b) if t in names and names[t] != i} for i, (h, ns, b) in enumerate(chunks)}
    order, seen = [], set()
    def visit(i):
        if i in seen: return
        seen.add(i)
        for j in sorted(deps[i]): visit(j)
        order.append(i)
    for i in range(len(chunks)): visit(i)
    def head(i):
        h, ns, b = chunks[i]
        if "NotImpDefEnc" in b and not ns.endswith("SysGen") and "Proof.SysGen" not in h:
            h += "\nopen IsaWitness.Std.Cycle.Proof.SysGen"
        return h
    return [f"{head(i)}\n\n{chunks[i][2].strip()}\n\nend {chunks[i][1]}\n" for i in order]
# D614/l4-fidelity: the classifier moved to Base [F] (IsaWitness.Base.Interface.Classify (module path; launch-1 06:58Z)), same names and namespace.
DROPDEF = {"S3ClassifiedScopedV2", "LandScopeQ357", "allForms", "matchesForm", "classifyForm", "classifyFormAbove"}  # LandScopeQ357: configured variant, unsigned (l4-fidelity 02:52Z)
def dropdefs(body):
    out = []; skip = False
    for l in body.split("\n"):
        m = re.match(r"^(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev) (\S+)", l)
        if m: skip = m.group(1) in DROPDEF
        if skip and m and out and out[-1].endswith("-/"):
            while out and not out[-1].startswith("/--"): out.pop()
            if out: out.pop()
        if skip and l == "": skip = False; continue
        if not skip: out.append(l)
    return "\n".join(out)
def thm2prop(body):
    """theorem NAME BINDERS : CONCL := …  ->  def STMT : Prop := ∀ BINDERS, CONCL"""
    out = []; L = body.split("\n"); i = 0
    while i < len(L):
        m = re.match(r"^theorem (\S+)(.*)$", L[i])
        if not m: out.append(L[i]); i += 1; continue
        j = i; txt = [L[i]]
        while not re.search(r":= …\s*$", txt[-1]): j += 1; txt.append(L[j])
        i = j + 1
        name = m.group(1); new = STMT.get(name, "DROP")
        if new is None or new == "DROP":
            # drop the theorem and its doc comment
            while out and (out[-1].startswith("/--") or out[-1].startswith("  ") or out[-1].endswith("-/") or out[-1].startswith("`")):
                if out[-1].startswith("/--"): out.pop(); break
                out.pop()
            continue
        s = "\n".join(txt)[len("theorem " + name):]
        s = re.sub(r"\s*:= …\s*$", "", s)
        d = 0; k = None
        for p, ch in enumerate(s):
            if ch in "([{⦃": d += 1
            elif ch in ")]}⦄": d -= 1
            elif ch == ":" and d == 0 and s[p+1:p+2] != "=": k = p; break
        binders, concl = s[:k].strip(), s[k+1:].strip()
        out.append(f"def {new} : Prop :=")
        out.append(f"  ∀ {binders},\n    {concl}" if binders else f"  {concl}")
    return "\n".join(out)
MODS = {  # module -> list of sources in order (refset section, FILE slice, SIGNED slice, OLD defs)
 "NonInventory": [("COPY", "IsaWitness/Std/Cycle/NonInventory.lean")],
 # NEW (D611/D582): the call/view vocabulary FormValid's Q and V name (viewQuiet_ok := ViewQuietTS entryReadLocs
 # PartTakenTerm). Old-tree defs, verbatim; ExcArgsOK/ExcOK/PartTakenQ follow from lane-c's text.
 "S3.Calls": [("OLD", "IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean", ["Prog.Late"], "IsaWitness.Std"),
              ("OLD", "IsaWitness/Std/Cycle/Kit/Receipt/Defs/Transport.lean", ["entryReadLocs"], "IsaWitness.Std.Exception.Iesb"),
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3TerminalCallStrict/Defs.lean", ["Prog.ViewQuietTS"], "IsaWitness.Std"),
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3TakenQ.lean", ["PartTakenTerm"], "IsaWitness.Std.Cycle.Proof"),
              # NEW (D582): the census call condition FormValid.callArgs_ok names (ExcArgsOK), with its
              # closure: PartTakenQ and its EL3 trap residue, ExcOK. Old-tree defs, verbatim.
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3ExcCallsSveSme/Defs.lean", ["EntryLivenessKindExt"],
               "IsaWitness.Std.Cycle.Proof", "open IsaWitness.Std.Exception"),
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3El3Traps/Defs.lean", ["EL3VecTrap", "EL3As0Trap", "EL3TrapCall"],
               "IsaWitness.Std.Cycle.Proof", "open IsaWitness.Std.Exception"),
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3TakenQ.lean",
               ["ExcCallPremise", "EL3WfxTrap", "EL3PacTrap", "EL3RouteTrap", "EL3TrapCallR", "SysImpOut", "SysScope",
                "PartTakenQ"], "IsaWitness.Std.Cycle.Proof",
               "open IsaWitness.Std.Exception IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor\n"
               "open IsaWitness.Std.Forms.Branch"),
              ("OLD", "IsaWitness/Std/Cycle/Proof/S3CallArgsAuto.lean", ["TargetOK", "KindOK", "ExcOK", "ExcArgsOK"],
               "IsaWitness.Std.Cycle.Proof.S3CallArgsAuto", "open IsaWitness.Std.SimdAccess IsaWitness.Std.Exception")],
 "Vocab": [("s3-scoped-v2.lean.txt", "IsaWitness/Std/Cycle/AllForms/Defs.lean"),
           ("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/Defs/Defs.lean"),
           ("vocabulary.lean.txt", "IsaWitness/Std/Cycle/DataMemory.lean"),
           ("vocabulary.lean.txt", "IsaWitness/Std/Cycle/OutcomeFootprint.lean"),
           ("vocabulary.lean.txt", "IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean")],
 "Outcome": [("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/OutcomeDefs.lean"),
             ("vocabulary.lean.txt", "IsaWitness/Std/Cycle/Proof/S3Words.lean"),
             ("vocabulary.lean.txt", "IsaWitness/Std/Cycle/Proof/S3PartStmts.lean")],
 "S3.Hyp": [("FILE", "new-card/S3ThinV2.lean", "/-- The S3 hypotheses with the canonical inventory", "/-- The signed `S3Hyp` (D577)", "IsaWitness.Std.Cycle.Proof")],
 "S3.Scope": [("s3-scoped-v2.lean.txt", "*scope*")],
 "S3.V2": [("s3-scoped-v2.lean.txt", "IsaWitness/Std/Cycle/Proof/S3PartSeeRetryV2.lean"),
           ("FILE", "new-card/S3ThinV2.lean", "/-- VERBATIM S3ScopedV2.lean (RetryTailV2)", "/-- VERBATIM S3ScopedV2.lean:68", "IsaWitness.Std.Cycle.Proof"),
           ("FILE", "new-card/S3ThinV2.lean", "/-- **Thin S3 V2.** -/", "/-! ### Release.Signed", "IsaWitness.Std.Cycle.Proof")],
 "S4": [("FILE", "new-card/SignedProps.lean", "/-- Outcome of `__FetchInstr pc`", "def s5_endOfInstruction_stmt", "IsaWitness.Std.Cycle")],
 "S5": [("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/Proof/S5EndOfInstr.lean")],
 "S6": [("FILE", "new-card/SignedProps.lean", "/-- **S6 (Exception entry interface).**", "/-- **S7c (Optional decoder coverage).**", "IsaWitness.Std.Cycle")],
 "S7": [("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/Defs.lean"),
        ("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/Proof/S7Complete.lean"),
        ("cycle-s3-s7.lean.txt", "IsaWitness/Std/Cycle/Proof/S7Classify.lean"),
        ("FILE", "new-card/SignedProps.lean", "/-- **S7c (Optional decoder coverage).**", "end IsaWitness.Std.RewriteDraft", "IsaWitness.Std.Cycle")],
}
V2OWN = {"IsaWitness/Std/Cycle/Proof/S3PartSeeRetryV2.lean", "IsaWitness/Std/Cycle/Proof/S3ScopedV2.lean",
         "IsaWitness/Std/Cycle/Proof/S3ClassifiedFullV2.lean",
         "IsaWitness/Std/Cycle/AllForms/Defs.lean"}
ORDER = ["NonInventory", "Vocab", "Outcome", "S3.Calls", "S3.Hyp", "S3.Scope", "S3.V2", "S4", "S5", "S6", "S7"]
# D611(b): NonInventory is ModelIface.Decode [F]. In tree mode S7 imports Decode's module and no copy is emitted;
# in check mode (PREFIX != IsaWitness.Cycle) a copy is emitted as DecodeShim.NonInventory for compile checks only.
DECODE_NONINV = "IsaWitness.ModelIface.Decode.Interface.NonInventory"
BASE_CLASSIFY = "IsaWitness.Base.Interface.Classify"
# NEW (D582 helpers): the [F] homes of the non-Cycle defs S3.Calls names (runtime-arch, arch/mi-p 05a6e4296c9;
# lane-c, base/lanec). v10 names and namespaces unchanged. In check mode they come from CycleDeps (v10cold).
MD = "IsaWitness.ModelIface.Core.Interface.ModelDefs."
CALLS_EXT = ["IsaWitness.Base.Interface.Features", "IsaWitness.Base.Interface.MemCall", "IsaWitness.Base.Interface.EndOfDecode",
             "IsaWitness.Base.Interface.Regime", "IsaWitness.Arch.Interface.Exception.Entry",
             MD + "Model.SimdAccess.Defs", MD + "Kit.VectorEnable.Defs", MD + "Kit.LoadStore.BigEndian.Defs",
             MD + "Kit.LoadStore.LS64V0.Defs", MD + "Kit.Memory.Defs.Security", MD + "Kit.Memory.Defs.AccDescEL0",
             MD + "Kit.Branch.GcsPlan.Defs", MD + "Arch.Exception.Defs.EntryLiveness",
             MD + "Arch.Memory.Defs.MemPlanStmt", MD + "Arch.SysTableFpModel.Defs"]
# NEW (D682): PartTakenQ's single-write clause admits the SIMD store-release descriptor (STL1/STLUR SIMD,
# markASIMDAcqRel), as v10's final S3 gate did (Cycle/Proof/S3WriteV2: SimdRelease, WriteFlagsV2). The other
# clauses are unchanged. Unsigned D582 vocabulary (no signed text names PartTakenQ or ExcArgsOK).
SIMD_REL = """/-- NEW (D682): the SIMD store-release access descriptor: ASIMD, release only (no acquire), not
exclusive, not limited-ordered, not non-temporal (v10 `Cycle/Proof/S3WriteV2.SimdRelease`). -/
def SimdRelease (a : AccessDescriptor) : Prop :=
  a.acctype = .AccessType_ASIMD \u2227 a.relsc = true \u2227 a.acqsc = false \u2227
  a.acqpc = false \u2227 a.exclusive = false \u2227 a.limitedordered = false \u2227 a.nontemporal = false

/-- Canonical pure Q-side"""
AMEND = {"S3.Calls": [
    ("/-- Canonical pure Q-side", SIMD_REL),
    ("((acc.acqsc || acc.acqpc || acc.relsc) = true \u2192 acc.acctype = .AccessType_GPR)\n",
     "((acc.acqsc || acc.acqpc || acc.relsc) = true \u2192 acc.acctype = .AccessType_GPR \u2228 SimdRelease acc)\n"),
    # NEW (D689): the defect scope of v10's CensusQ (NoDefectQ, decision 167). A modelled model defect call
    # (ModelDefect.ldxpOverlap128, LDXP Rt = Rt2) is excluded, as S3 Hyp's signed noLdxpDefect amendment
    # (trust list) excludes every fetched trigger word.
    ("  | _, s, .exc e => ExcOK s.regs e\n",
     "  | _, s, .exc e => ExcOK s.regs e\n"
     "  -- NEW (D689): a modelled model defect is out of the census (decision 167; S3 Hyp `noLdxpDefect`).\n"
     "  | _, _, .defect _ => True\n")]}
D623E = {"Vocab": [("  | G, .setRegs g _ _ k =>", "  | G, .setRegs g _ k =>")],
         "S3.Calls": [("  | .setRegs _ fp _ k =>", "  | .setRegs _ fp k =>")]}
# NEW (in-tree trial vs rewrite 5f405c8): the Base [F] modules Vocab names, plus the model re-export (D592), which
# replaces CycleDeps in tree mode. In check mode these all come from CycleDeps (v10cold).
MODEL_IFACE = "IsaWitness.ModelIface.Core.Interface.Model"
VOCAB_EXT = [BASE_CLASSIFY] + ["IsaWitness.Base.Interface." + b for b in
                               ["FormSchema", "Features", "MemCall", "Readiness", "ReadinessCycle", "Regime"]]
# Arch [F] homes of the rest (runtime-arch, arch fc232201c49; not landed yet).
VOCAB_ARCH = ["IsaWitness.Arch.Interface." + a for a in
              ["Translate.Spec", "Translate.Equiv", "Translate.View", "Memory.Store", "Exception.Iesb",
               "Exception.Entry", "Debug"]]
EXT = {"Vocab": VOCAB_EXT + VOCAB_ARCH + [MODEL_IFACE], "S7": [DECODE_NONINV], "S3.Calls": CALLS_EXT}
CHECK_SHIM = {DECODE_NONINV: "DecodeShim.NonInventory", BASE_CLASSIFY: "BaseShim.Classify",
              **{e: None for e in CALLS_EXT}, **{e: None for e in VOCAB_EXT[1:] + VOCAB_ARCH}, MODEL_IFACE: "CycleDeps"}
DEPS = {"NonInventory": [], "Vocab": [], "S3.Calls": ["Outcome"], "Outcome": ["Vocab"], "S3.Hyp": ["Outcome"], "S3.Scope": ["S3.Hyp"], "S3.V2": ["S3.Scope"],
        "S4": ["Outcome"], "S5": ["Vocab"], "S6": ["Outcome"], "S7": ["Outcome"]}
secs = {f: sections(f) for f in {"cycle-s3-s7.lean.txt", "s3-scoped-v2.lean.txt", "vocabulary.lean.txt"}}
oldimports = set()
for mod in ORDER:
    parts = []
    if MODS[mod][0][0] == "COPY":
        if mod == "NonInventory" and PREFIX == TREE: continue   # D611(b): Decode [F]
        src = open(OLD + MODS[mod][0][1]).read()
        body = re.sub(r"^module\n(?:public import [^\n]*\n)+", "", src, count=1, flags=re.M)
        body = re.sub(r"^/-\nCopyright[^\n]*\n-/\n", "", body)
        txt = (f"/-\nCopyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.\n-/\n"
               f"module\npublic import CycleDeps\n" + body)
        p_ = os.path.join(OUT, *PREFIX.split("."), *mod.split(".")) + ".lean"
        if mod == "NonInventory": p_ = os.path.join(OUT, "DecodeShim", "NonInventory.lean")
        os.makedirs(os.path.dirname(p_), exist_ok=True); open(p_, "w").write(txt)
        print(mod, txt.count("\n"), "lines (copied, generated)"); continue
    ents = MODS[mod] + MODS.get(mod + "+", [])
    for ent in ents:
        if ent[0] == "SIGNED":
            _, a, b, ns = ent
            T = open(os.path.expanduser("~/fleet/rw/cycle/docs/statements/historical/cycle-phase0-statements.lean.txt")).read()
            body = T[T.index(a):T.index(b)].rstrip()
            body = re.sub(r":= by\n\s*-- PHASE-0 PLACEHOLDER[^\n]*\n\s*sorry", ":= …", body)
            body = thm2prop(body)
            parts.append(f"-- source: docs/statements/historical/cycle-phase0-statements.lean.txt (SIGNED text, D577)\nnamespace {ns}\nopen Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions\nopen IsaWitness.Std\nopen IsaWitness.Std.Regime (haveEL noAArch32Above)\nopen IsaWitness.Std.UserView (ifetchAcc cycleDraws userPrefix userFetchAddr userMid execHandler userEnd)\n\n{body}\n\nend {ns}\n")
            continue
        if ent[0] == "OLD":
            _, f, want, ns = ent[:4]; xopen = (ent[4] + "\n") if len(ent) > 4 else ""
            L = open(OLD + f).read().split("\n"); got = []
            for i, l in enumerate(L):
                m = re.match(r"^(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev|inductive) (\S+)", l)
                if m and m.group(1) in want:
                    a = i
                    if a > 0 and L[a-1].strip().endswith("-/"):          # take the whole doc comment
                        while a > 0 and "/--" not in L[a-1]: a -= 1
                        a -= 1
                    b = i
                    while b < len(L) and L[b] != "": b += 1
                    got.append("\n".join(L[a:b]))
            parts.append(f"-- source: {f} (old tree; missing from the refset closure)\nnamespace {ns}\nopen Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions\nopen IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof\n" + xopen + "\n" + "\n\n".join(got) + f"\n\nend {ns}\n")
            continue
        if ent[0] == "FILE":
            _, f, a, b, ns = ent; T = open(RS + f).read(); body = T[T.index(a):T.index(b)].rstrip()
            parts.append(f"-- source: {f} (l4-fidelity thin draft)\nnamespace {ns}\nopen Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions\nopen IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof\n\n{body}\n\nend {ns}\n")
            continue
        fn, src = ent
        for path, ns, lines in secs[fn]:
            if (src == "*scope*" and path not in V2OWN) or path == src:
                p = OLD + path
                if os.path.exists(p):
                    for l in open(p):
                        m = re.match(r"^(?:public )?import (?:all )?(\S+)", l)
                        if m and not m.group(1).startswith("IsaWitness.Std.Cycle"): oldimports.add(m.group(1))
                opens = [l[3:] for l in lines if l.startswith("-- open ")]
                body = "\n".join(l for l in lines if not l.startswith("-- open "))
                body = thm2prop(dropdefs(body)).strip("\n")
                parts.append(f"-- source: {path}\nnamespace {ns}\n" + "\n".join(opens) + "\n\n" + body + f"\n\nend {ns}\n")
    if mod == "S3.Scope": parts = topo(parts)
    if mod == "NonInventory" and PREFIX == TREE: continue
    ext = [(CHECK_SHIM[e] if PREFIX != TREE else e) for e in EXT.get(mod, [])]
    ext = [e for e in ext if e]
    imps = "\n".join([f"public import {PREFIX}.{d}" for d in DEPS[mod]] + [f"public import {e}" for e in ext]
                     + ([] if DEPS[mod] or mod in EXT else ["public import CycleDeps"]))
    txt = (f"/-\nCopyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.\n-/\n"
           f"module\n{imps}\n{PRE.get(mod, '')}\n@[expose] public section\n\n/-! # Cycle.{mod}: foundational (statements only; text verbatim from the\n"
           f"signed-statement reference set, theorems restated as `Prop`s). -/\n\nset_option autoImplicit false\n\n"
           + "\n".join(parts))
    # NEW (D651, D623 option e): Prog is data-only, so setRegs loses its `frames` argument (g fp k). Tree mode
    # only: the check build against v10cold still has the 4-argument constructor. Each rewrite must hit.
    for a, b in AMEND.get(mod, []):            # both modes; each rewrite must hit exactly once
        assert txt.count(a) == 1, (mod, a)
        txt = txt.replace(a, b)
    if PREFIX == TREE:
        for a, b in D623E.get(mod, []):
            assert txt.count(a) == 1, (mod, a)
            txt = txt.replace(a, b)
    p = os.path.join(OUT, *PREFIX.split("."), *mod.split(".")) + ".lean"
    if mod == "NonInventory": p = os.path.join(OUT, "DecodeShim", "NonInventory.lean")
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w").write(txt)
    print(mod, txt.count("\n"), "lines")
open(os.path.join(OUT, "imports.txt"), "w").write("\n".join(sorted(oldimports)) + "\n")
print(len(oldimports), "old non-Cycle imports")

# check mode: Base's Classify against the old tree (Base.Form -> CycleDeps), for compile checks only
if PREFIX != TREE:
    src = open(os.path.expanduser("~/fleet/sprint/rewrite/formrows-draft/base/Classify.lean")).read()
    src = re.sub(r"public import IsaWitness\.Base\.(Interface\.)?Form\b", "public import CycleDeps", src)
    os.makedirs(os.path.join(OUT, "BaseShim"), exist_ok=True)
    open(os.path.join(OUT, "BaseShim", "Classify.lean"), "w").write(src)
