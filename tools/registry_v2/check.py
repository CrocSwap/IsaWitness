"""Run with the path to the pinned --decoder-index output."""
from pathlib import Path
import sys
import json
from generate import assembly, read_index, registrations


def rejects(fn, arg):
    try:
        fn(arg)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


raw = Path(sys.argv[1]).read_bytes()
index = read_index(raw)
rows = Path(__file__).with_name("pilot.tsv").read_text().splitlines()


def parse(lines):
    return registrations(index, lines)


entries = parse(rows)
assert assembly(entries) == assembly(parse(rows[:1] + rows[:0:-1]))
rejects(parse, rows + rows[1:2])
rejects(parse, rows[:-1] + [rows[-1].replace("DataProcReg", "SME")])
rejects(parse, rows[:-1] + [rows[-1].replace("AddSubCarry.Sbcs", "Cssc.Abs")])
rejects(parse, rows[:-1] + [rows[-1].replace("pilot_AddSubCarry_Sbcs", "invalid name")])
groups = json.loads(raw)["groups"]
groups[1]["clauses"].reverse()
rejects(read_index, json.dumps(dict(index, groups=groups)).encode())
rejects(read_index, raw.replace(b"decode_abs_", b"decode_new_", 1))
expected = Path("IsaWitness/Std/Cycle/RegistryV2/Pilot/Generated.lean")
assert expected.read_text() == assembly(entries)
print("pilot exact, reorder invariant, six negative controls rejected")
