#!/usr/bin/env python3
"""Shared mechanical v10 -> rewrite FormsStep porter utilities (D937 / D969)."""
import re, subprocess

def git_show(path):
    return subprocess.check_output(["git", "show", f"main:{path}"], text=True)

def load_form_rows():
    form_txt = open("IsaWitness/Base/Interface/Form.lean").read().replace("\\\n      ", "")
    rows = {}
    for m in re.finditer(
        r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
        form_txt,
    ):
        rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))
    return rows

def strip_ns(txt, ns_prefix):
    lines = txt.splitlines()
    start = 0
    for i, l in enumerate(lines):
        if l.startswith(ns_prefix):
            start = i + 1
            break
    end = len(lines)
    end_prefix = "end " + ns_prefix.split(" ", 1)[1]
    for i in range(len(lines) - 1, -1, -1):
        if lines[i].startswith(end_prefix):
            end = i
            break
    return "\n".join(lines[start:end])

def mech_port_body(body):
    # Strip *_reads theorems (already discharged in Forms/Table/Reads)
    body = re.sub(
        r"(?:private )?theorem \w+_reads\b.*?(?=\n(?:private |noncomputable |theorem |def |abbrev |inductive |structure |/-|$))",
        "",
        body,
        flags=re.S,
    )
    reps = [
        ("RangeFold.runIndexed", "hRF.runIndexed"),
        ("RangeFold.mem_bounds", "hRF.mem_bounds"),
        ("RangeFold.runFrom", "v10RangeFoldFrom"),
        ("RangeFold.run ", "v10RangeFoldRun "),
        ("RangeFold.run\n", "v10RangeFoldRun\n"),
        ("g.pack_overwrites", "shape_fold_packed g"),
        ("VectorLanes.element_run", "element_run"),
        ("VectorLanes.insert_run", "insert_run"),
        ("SimdReg.readV_run", "readV_run"),
        ("VectorHalves.getWrite", "hVH.getWrite"),
        ("VectorResult.result_run", "hVR.result_run"),
        ("PreSail.occLabel_run", "occLabel_run"),
        ("occLabel ", "PreSail.occLabel "),
        ("PreSail.PreSail.occLabel", "PreSail.occLabel"),
    ]
    for a, b in reps:
        body = body.replace(a, b)
    return body

def wrap_c6(text, limit=100):
    """Mechanically wrap any line > limit cols at safe whitespace/punctuation boundaries."""
    out = []
    for line in text.splitlines():
        if len(line) <= limit:
            out.append(line)
            continue
        # Don't break inside string literals if possible; split at last space <= limit-2
        indent = len(line) - len(line.lstrip(" "))
        cont_indent = " " * min(indent + 4, 24)
        cur = line
        while len(cur) > limit:
            # Find safe split point (space not inside quotes)
            in_str = False
            best = -1
            for idx, ch in enumerate(cur[: limit - 1]):
                if ch == '"' and (idx == 0 or cur[idx - 1] != '\\'):
                    in_str = not in_str
                elif ch == ' ' and not in_str and idx > indent + 2:
                    if not cur[:idx].endswith(" at") and not cur[idx + 1:].lstrip().startswith("⊢"):
                        best = idx
            if best == -1:
                # Fallback: split at first space after indent
                sp = cur.find(" ", indent + 2)
                if sp == -1:
                    break
                best = sp
            out.append(cur[:best].rstrip())
            cur = cont_indent + cur[best + 1 :].lstrip()
        out.append(cur)
    return "\n".join(out) + "\n"
