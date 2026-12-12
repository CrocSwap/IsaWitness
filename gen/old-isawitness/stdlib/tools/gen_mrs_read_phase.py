#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate GB10 MRS phase receipts from the ten source-ordered Sail read tables."""
from pathlib import Path
import re

from gen_mrs_read_outcomes import AUTO, BASE, HEADER, PREFIX, STDLIB, source_cases

CHIP = STDLIB.parent / "chip/IsaWitness/Chip/GB10"
GEN_HEADER = HEADER.replace("gen_mrs_read_outcomes.py", "gen_mrs_read_phase.py")
PARAMS = "(el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)"
SELECTOR = "(op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4)"
FIELDS = "op0 op1 CRn op2 CRm"
ARGS = "el " + FIELDS + " t"
OPEN = """
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.MrsDispatch
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 16000
"""
END = "\nend IsaWitness.Chip.GB10.MsrPhase\nend\n"
EXTRA = """import all IsaWitness.Std.UserView.DecodeEL0.MrsReadSelection
import all IsaWitness.Std.UserView.DecodeEL0.MrsSelectorTable
"""

def nest(proofs, tail):
    for proof in reversed(proofs):
        tail = f"{proof} ({tail})"
    return tail

def main():
    segments = source_cases()
    out = CHIP / "MrsReadPhaseRows"
    out.mkdir(exist_ok=True)
    receipts = {}
    for f in sorted((BASE / "SystemEl0Undefined").glob("Read*.lean")):
        for name in re.findall(r"^#system_el0_undefined(?:_ext)? ArmFull.Functions\.(\w+)", f.read_text(), re.M):
            receipts[name] = f.stem
    for i, rows in segments.items():
        imports = sorted({receipts[h] for _,h in rows if h in receipts})
        code = GEN_HEADER + "public import IsaWitness.Chip.GB10.MrsReadPhaseHelpers\n" + EXTRA
        code += "".join(f"import {PREFIX}SystemEl0Undefined.{name}\n" for name in imports) + OPEN
        handler_names = {}
        for _,handler in rows:
            if handler in handler_names:
                continue
            name = f"leaf{len(handler_names)}"
            handler_names[handler] = name
            code += f"\nprivate theorem {name} {PARAMS} :\n    Keeps ({handler} {ARGS}) := "
            if handler in receipts:
                code += f"direct_undefined (SystemEl0Undefined.{handler}_el0 {ARGS})\n"
            else:
                code += f"by\n  unfold {handler}\n  msr_steps_no_unfold\n"
        # Give each elaborator invocation a small decision list. The equality
        # against the admitted Sail segment checks that the partition is exact.
        groups = []
        for start in range(0,len(rows),12):
            chunk = f"chunk{len(groups)}"
            groups.append(chunk)
            subset = rows[start:start+12]
            entries = ",\n  ".join(f"⟨{guard}, {h}⟩" for guard,h in subset)
            code += f"\nprivate def {chunk} {SELECTOR} : List (Bool × MrsDispatch.Handler) := [\n  {entries}\n]\n"
            code += f"private theorem {chunk}Keeps {PARAMS} (other : SailM Unit) (ok : Keeps other) :\n"
            code += f"    Keeps (selectFirst ({chunk} {FIELDS}) (fun h => h {ARGS}) other) := by\n"
            code += f"  unfold {chunk}\n  exact " + nest([f"readCase ({handler_names[h]} {ARGS})" for _,h in subset],"ok") + "\n"
        code += f"\nprivate theorem readSegment{i} {PARAMS} (other : SailM Unit) (ok : Keeps other) :\n"
        code += f"    Keeps (selectFirst (MrsDispatch.cases{i} {FIELDS}) (fun h => h {ARGS}) other) := by\n"
        table = " ++ ".join(f"{name} {FIELDS}" for name in groups)
        code += f"  rw [show MrsDispatch.cases{i} {FIELDS} = {table} from rfl]\n"
        if len(groups)>1:
            code += "  simp only [selectFirst_append]\n"
        code += "  exact " + nest([f"{name}Keeps {ARGS} _" for name in groups],"ok") + "\n"
        (out/f"Segment{i}.lean").write_text(code + END)
    code = GEN_HEADER + "".join(f"public import IsaWitness.Chip.GB10.MrsReadPhaseRows.Segment{i}\n" for i in segments) + EXTRA + OPEN
    code = code.replace(EXTRA, "".join(f"import all IsaWitness.Chip.GB10.MrsReadPhaseRows.Segment{i}\n" for i in segments) + EXTRA)
    code += f"\n/-- Every MRS selector preserves the active cycle or reaches its epilogue, including unallocated reads. -/\n"
    code += f"theorem readDispatcher {PARAMS} : Keeps ({AUTO} {ARGS}) := by\n"
    code += "  rw [dispatch_eq, selectedHandler, ← selectFirst_option]\n  simp only [casesAll, selectFirst_append]\n"
    code += "  exact " + nest([f"readSegment{i} {ARGS} _" for i in segments],"readFallback op0 op1 op2 CRn CRm t") + "\n\n#print axioms readDispatcher\n"
    (CHIP/"MrsReadPhaseDispatcher.lean").write_text(code + END)

if __name__ == "__main__":
    main()
