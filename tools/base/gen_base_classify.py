"""gen_base_classify.py STATEMENTS_DIR OUT: IsaWitness.Base.Classify (D610/D614, l4-fidelity). The classifier is a
function of the row table, so it sits next to it in Base [F]. Everything is copied verbatim from v10 (signed text:
s3-scoped-v2 allForms/matchesForm, cycle-s3-s7 classifyForm/classifyFormAbove), with the docs re-flowed to C6
and the namespace IsaWitness.Std.Cycle kept, so no name changes; NAMEMAP gets module rows only.
Not copied: formsDisjoint/overlappingPairs/addImmForm (not signed, used by no signed text)."""
import re, sys
ref, out = sys.argv[1:3]  # ref = docs/statements (the signed texts; signed text governs)
# LITERAL mode (launch-1 06:58Z, C7/review #7; needs Doug's note): allForms is a generated literal list, and
# the private module CHECK (argv[4]: Form.lean, argv[5]: check path) proves it equals gen_all_forms% by rfl.
LITERAL = len(sys.argv) > 3
import textwrap
def reflow(doc):  # D591: re-wrap only; code spans kept whole; token text unchanged
    if all(len(l) <= 100 for l in doc): return doc
    t = " ".join(l.strip() for l in doc)
    t = re.sub(r"`[^`]*`", lambda m: m.group(0).replace(" ", "\x00"), t)
    o = [l.replace("\x00", " ") for l in textwrap.wrap(t, 100, break_long_words=False, break_on_hyphens=False)]
    assert all(len(l) <= 100 for l in o) and " ".join(o).split() == t.replace("\x00", " ").split()
    return o
def block(t, head):
    L = t.split("\n"); i = next(k for k, l in enumerate(L) if l.startswith(head))
    s = i
    if L[i - 1].rstrip().endswith("-/"):
        s = i - 1
        while not L[s].startswith("/--"): s -= 1
    j = i
    while j + 1 < len(L) and L[j + 1].strip(): j += 1
    return "\n".join(reflow(L[s:i]) + L[i:j + 1])
# The elaborator behind the signed `gen_all_forms%` (v10 Std/Cycle/AllForms/Defs.lean, verbatim): it lists the
# constructors of `Form` in declaration order, so `allForms` is never hand-written.
elab = """local elab "gen_all_forms%" : term => do
  let .inductInfo info ← getConstInfo ``IsaWitness.Std.Form
    | throwError "expected inductive type IsaWitness.Std.Form"
  let formTy := Lean.mkConst ``IsaWitness.Std.Form
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) formTy
  let consFn := mkApp (Lean.mkConst ``List.cons [Lean.Level.zero]) formTy
  let listExpr := info.ctors.foldr (fun ctor acc => mkApp2 consFn (Lean.mkConst ctor) acc) nilExpr
  return listExpr"""
S3 = open(ref + "/s3-scoped-v2.lean.txt").read(); C = open(ref + "/cycle-s3-s7.lean.txt").read()
parts = [block(S3, "def allForms"), block(S3, "def matchesForm"), block(C, "def classifyForm "), block(C, "def classifyFormAbove")]
HDR_IMPORT = "public import IsaWitness.Base.Interface.Form\npublic meta import Lean\n\nopen Lean Elab Term Meta\n\n" + elab + "\n"
if LITERAL:
    F = open(sys.argv[4]).read().split("\n")
    i = next(k for k, l in enumerate(F) if l.startswith("inductive Form where"))
    ctors = []
    for l in F[i + 1:]:
        m = re.match(r"^  \| (\S+)", l)
        if not m:
            if l.strip().startswith("deriving") or not l.strip(): break
            continue
        ctors.append(m.group(1))
    assert len(ctors) == 786 and len(set(ctors)) == 786, len(ctors)
    lit = "def allForms : List Form := [\n" + ",\n".join("  ." + c for c in ctors) + "]"
    a = parts[0].split("\n"); k = next(j for j, l in enumerate(a) if l.startswith("def allForms"))
    a[k] = lit
    a[k - 1] = a[k - 1].replace("generated mechanically from the inductive type.", "generated mechanically from the inductive type (as a literal list, checked equal to the constructor list in Base.AllFormsCheck).") if False else a[k - 1]
    parts[0] = "\n".join(a)
    HDR_IMPORT = "public import IsaWitness.Base.Interface.Form\n"
    chk = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
/-
l4-fidelity (C7/review #7, launch-1 06:58Z): the literal `allForms` of Base.Interface.Classify is
the constructor list of `Form`, in declaration order. Private to Base (no namespace imports it).
-/
module
import IsaWitness.Base.Interface.Classify
public meta import Lean

open Lean Elab Term Meta

""" + elab + """

namespace IsaWitness.Std.Cycle
set_option maxRecDepth 8192

/-- The generated literal `allForms` is exactly the signed `gen_all_forms%` value. -/
theorem allForms_eq_ctors : allForms = gen_all_forms% := rfl

end IsaWitness.Std.Cycle
"""
    assert all(len(l) <= 100 for l in chk.split("\n"))
    open(sys.argv[5], "w").write(chk)
text = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
/-
l4-fidelity (D610/D614): the word classifier over the Base.Form row table, moved here from
Cycle so that ModelIface.Decode [F] (the signed S7c statement) needs only Base [F]. Verbatim
signed text; namespace IsaWitness.Std.Cycle kept.
-/
module
""" + HDR_IMPORT + """
@[expose] public section

namespace IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192

""" + "\n\n".join(parts) + "\n\nend IsaWitness.Std.Cycle\nend\n"
long = [l for l in text.split("\n") if len(l) > 100]
assert not long, long
open(out, "w").write(text); print(out, text.count("\n"), "lines")
