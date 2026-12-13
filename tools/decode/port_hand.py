#!/usr/bin/env python3
"""Port the hand-written v10 Base.Decode modules into IsaWitness.ModelIface.Decode (D614).
Mechanical: namespace rename, model import in place of Base.Features (imported only for the model),
`import all` -> `import` with `private` dropped (D585: public inside the namespace). Usage: port_hand.py <v10 tree>"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = "IsaWitness/Std/Base/Decode"
MODULES = ["SimdRouting", "FixedBits", "LdstRouting", "LdstRouting/Defs", "Binding", "Binding/Defs", "BitMasks"]
VOCAB = "IsaWitness.ModelIface.Core.Interface.Vocab"
NONCOMPUTABLE = "namespace IsaWitness.ModelIface.Decode.BitMasks"
RENAME = [
    ("IsaWitness.Std.Base.Decode.", "IsaWitness.ModelIface.Decode."),
    ("IsaWitness.Std.Decode", "IsaWitness.ModelIface.Decode"),
    ("IsaWitness.Std.BitMasks", "IsaWitness.ModelIface.Decode.BitMasks"),
]


def port(text):
    # Base.Features was imported for the model and IsaWitness.Std.State, now in ModelIface.Core [F] (Vocab)
    text = text.replace("public import IsaWitness.Std.Base.Features\n", "public import ArmFull\npublic import " + VOCAB + "\n")
    text = text.replace("import IsaWitness.Std.Base.Features\n", "import " + VOCAB + "\n")
    for a, b in RENAME:
        text = text.replace(a, b)
    text = re.sub(r"^import all (\S+)\n", "", text, flags=re.M)  # its public import is already present
    text = re.sub(r"^private (?=(?:noncomputable |partial )?(?:theorem|lemma|def|abbrev|structure|inductive|instance))",
                  "", text, flags=re.M)
    text = re.sub(r"^(namespace IsaWitness\.ModelIface\.Decode\S*)\n", r"\1\nopen IsaWitness.Std\n", text, count=1, flags=re.M)
    if NONCOMPUTABLE in text and "public section\n" in text:  # the rewrite model marks Sail helpers noncomputable
        text = text.replace("public section\n", "public noncomputable section\n", 1)
    lines, seen = [], set()
    for line in text.split("\n"):  # drop a duplicated model import
        if line.startswith("public import "):
            if line in seen: continue
            seen.add(line)
        lines.append(line)
    return "\n".join(lines)


if __name__ == "__main__":
    tree = Path(sys.argv[1])
    for m in MODULES:
        out = ROOT / "IsaWitness/ModelIface/Decode" / (m + ".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(port((tree / SRC / (m + ".lean")).read_text()))
        print(out.relative_to(ROOT))
