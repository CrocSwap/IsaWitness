"""D2305 D1.1: arm-start module generator for a generated load state (LDR X, unsigned offset).

Renders <Name>Arm.lean: hw/code/cls/start at <Name>.stS, the instruction's fields, the VA lemma,
from the `L` block of IscLoadArms (the generic `ldr_readReady` is cited, not copied).
usage: gen_arm.py <srcdir> <spec.json> <outdir>   (spec as gen_state.py's, plus "rn","rt","off")
"""
import json, os, re, sys

def _vas(spec):
    """(code page VA, data page VA) of a real-VA spec: gen_vstate's one layout (C3)."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import gen_vstate
    return gen_vstate.layout_vas(spec)


def base_of(spec):
    """The base register's value at the generated state: `sp` for Rn = 31, else the GPR. A
    mutant's `va_no_base` drops it (reviewer-2's planted case: the VA ignores the base). In
    gen_vstate's real-VA mode (`va`), `sp` and the `ptr` GPRs are data-page relative."""
    rn = spec["rn"]
    if spec.get("va_no_base"):
        return 0
    v = (int(spec.get("sp", "0"), 0) if rn == 31
         else int(spec.get("gpr", {}).get(str(rn), "0"), 0))
    if spec.get("va") and (rn == 31 or str(rn) in [str(k) for k in spec.get("ptr", [])]):
        v += _vas(spec)[1]
    return v


def slot_of(spec):
    """The data slot's VA: `dlo` (page 0) or, in real-VA mode, data page + `dlo`."""
    return spec["dlo"] + (_vas(spec)[1] if spec.get("va") else 0)


def pc_of(spec):
    return _vas(spec)[0] + 0x48 if spec.get("va") else 0x48


def va_pc(blk, spec):
    """Real-VA mode: the copied hand block's PC-byte literals (`0x48 + k`, k < the code size)
    become the real PC's, in the three forms the block uses them."""
    if not spec.get("va"):
        return blk
    pc, n = pc_of(spec), 4 * len(spec["words"])
    def f(m):
        k = int(m.group(2), 16) - 0x48
        return m.group(1) + "%#x" % (pc + k) + m.group(3) if 0 <= k < n else m.group(0)
    blk = re.sub(r"(readByte )(0x[0-9a-f]+)( )", f, blk)
    blk = re.sub(r"(BitVec\.ofNat 64 )(0x[0-9a-f]+)(\b)", f, blk)
    blk = re.sub(r"(\(|\b)(0x[0-9a-f]+)(#64)", f, blk)
    return re.sub(r", (show \()", r",\n    \1", blk)   # C6: one `show` per line


def single(spec):
    """Encoding, field record and site displacement for the single-register fixtures."""
    store = spec["rw"]
    rn, rt, kind = spec["rn"], spec["rt"], spec["single"]
    assert 0 <= rn <= 31 and 0 <= rt < 31
    bits = spec.get("width", 64)
    assert bits == 64 or (bits == 32 and (store or (kind == "reg" and rn != 31)))
    word = (0xf8000000 if bits == 64 else 0xb8000000) | (not store) << 22 | rn << 5 | rt
    op = "str" if store else "ldr"
    if kind == "reg":
        rm, opt, scale = spec["rm"], spec["opt"], spec["scale"]
        assert 0 <= rm < 31 and opt in (2, 3, 6, 7) and scale in (0, 1)
        word |= 0x200800 | rm << 16 | opt << 13 | scale << 12
        form = op.title() + "Reg"
        fields = f"Rm := {rm}#5, opt := {opt}#3, S := {scale}#1"
        start = 4569 if store else 4548
        mode = f".reg {rm}#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind {opt}#3) {(3 if bits == 64 else 2)*scale}"
        off = spec["off"]
    else:
        imm = spec["imm"]
        assert -256 <= imm < 256 and (kind == "unscaled" or rn != rt)
        word |= (imm & 511) << 12 | {"unscaled": 0, "pre": 3, "post": 1}[kind] << 10
        fields = f"imm9 := {imm & 511}#9"
        off = imm % (1 << 64)
        if kind == "unscaled":
            form = "Stur" if store else "Ldur"
            start = 4637 if store else 4616
            mode = f".unscaled {off:#x}#64"
        else:
            form = op.title() + "Imm" + kind.title()
            start = (4519 if store else 4465) + (3 if kind == "pre" else 0)
            mode = f".indexed {off:#x}#64 {str(kind == 'post').lower()}"
    return word, form, fields, dict(KS=str(list(range(start, start+3))), MODE=mode,
                                    DISP=hex(off), ASM=spec["asm"], DSZ=bits,
                                    OFFSET_PROOF=("unfold SingleMode.offset mode\n  "
                                        "unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64\n"
                                        "  rw [hg]\n  decide +kernel" if kind == "reg" else "rfl"))


def render(src, spec):
    if spec.get("pair"):
        return render_pair(src, spec)
    if spec.get("rw"):
        return render_store(src, spec)
    t = open(os.path.join(src, "IscLoadArms.lean")).read()
    name = spec["name"]; arm = name + "Arm"
    rn, rt, off = spec["rn"], spec["rt"], spec["off"]
    extra = {}
    if "single" in spec:
        word, form, operands, extra = single(spec)
        off = 0 if spec["single"] == "post" else int(extra["DISP"], 0)
    else:
        form, operands = "LdrImmU", f"imm12 := {off // 8}#12"
        assert off % 8 == 0 and off // 8 < 4096 and rt != 31
        word = 0xf9400000 | ((off // 8) << 10) | (rn << 5) | rt
    assert int(spec["words"][0], 16) == word, ("spec word 0 is not the LDR", hex(word))
    bs = " ".join("%#04x#8" % ((word >> (8 * i)) & 0xff) for i in range(4))
    a = t.index("@[expose]"); b = t.index("open IsaWitness.Release.Export.ReadReadyView in")
    setup = t[a:b].replace("namespace IsaWitness.Release.Export.IscLoadArms",
                           "namespace IsaWitness.Release.Export." + arm)
    a = t.index("/-! ## `L`"); b = t.index("/-! ## `P`")
    blk = t[a:b].rstrip() + "\n"
    blk = blk.replace("IscVarL", name).replace("0x08#8 0x04#8 0x40#8 0xf9#8", bs)
    blk = blk.replace("0xf9400408#32", "%#010x#32" % word)
    asm = "ldr x%d, [%s, #%#x]" % (rt, "sp" if rn == 31 else "x%d" % rn, off)
    blk = blk.replace("`ldr x8, [x0, #8]`", "`%s`" % asm)
    blk = va_pc(blk, spec)
    fields = ("/-- The fields of `%#010x`. -/\n"
              "def fieldsL : Forms.LoadStore.%s.Fields :=\n"
              "  { v := 1#1, %s, Rn := %d#5, Rt := %d#5 }\n\n"
              % (word, form, operands, rn, rt))
    va = ("theorem vaOff (i : Nat) :\n"
          "    (0#64 + %#x#64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (%#x + i) := by\n"
          "  apply BitVec.eq_of_toNat_eq\n"
          "  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]\n"
          "  omega\n" % (off, off))
    head = ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
            "public import IsaWitness.Release.Export.%sStart\n"
            "public import IsaWitness.Release.Export.IscLoadArms\n"
            "/-!\n# `%s`: the arm start at the generated state `%s.stS` (`%s`)\n\n"
            "GENERATED by `gen_arm.py` (D2305 D1, kind `synthesized`): do not edit.\n-/\n\n"
            % (name, arm, name, asm))
    out = head + setup + blk + "\n" + fields + va + "\nend IsaWitness.Release.Export.%s\n" % arm
    out = out.replace("Forms.LoadStore.LdrImmU", "Forms.LoadStore." + form)
    emit = {"FORMNS": "IsaWitness.Forms.Impl.Forms.LoadStore." + form, "A": arm,
            "START": "startL", "HW": "hwL", "CODE": "codeL", "CLS": "clsL", "FIELDS": "fieldsL",
            "READREADY": "IscLoadArms.ldr_readReady", "VAOFF": "vaOff", "S": name,
            "VALNAME": spec["valname"], "WORD": "%#010x" % word,
            "B0": "%#04x" % (word & 0xff), "B1": "%#04x" % ((word >> 8) & 0xff),
            "B2": "%#04x" % ((word >> 16) & 0xff), "B3": "%#04x" % (word >> 24),
            "KS": "[4471, 4472, 4473]", "DSZ": 64, "REGSZ": 64, "SG": "false",
            "RN": rn, "RT": rt, "OFF": "%#x" % off, "PC": "%#x" % pc_of(spec), "ASM": asm,
            "VA": "%#x" % ((off + base_of(spec)) % (1 << 64))}
    lva = (off + base_of(spec)) % (1 << 64)
    # review-citable G2: an unaligned load VA needs UnalignedReadOk per byte (a Normal leaf); an aligned
    # VA keeps the vacuous branch, so every aligned spec's output is byte-identical
    emit["UNALIGNED"] = ("(fun h => absurd h (by decide +kernel))" if lva % 8 == 0 else
        "(fun _ i hi => ReadReadyView.unalignedReadOk_of_normal (by rw [hrd i hi]; rfl) (by\n"
        "      rw [va8 i]\n"
        "      exact SvebLeafFlags.normalLeaf_site cclF s4F H reach hr hm\n"
        "        (%s.normalLeaf (%#x + i) (by have : i < 8 := hi; omega))))" % (name, lva))
    # review-citable G2: SingleMode.tc is false only for an unscaled access at Rn = 31 (an SP base)
    emit["TC"] = "false" if spec.get("single") == "unscaled" and spec["rn"] == 31 else "true"
    if extra:
        from emit import c6
        out = c6(out.replace(asm, extra["ASM"]))
        emit.update(extra)
        if extra["DSZ"] == 32:
            assert lva % 4 == 0, "this W fixture proof needs a word-aligned slot"
            # Keep the expected X-register result independent of the bytes mutated in the state.
            emit.update(REGSZ=32, EXPECT=spec["expect"] + "#64")
            out = out.replace("v := 1#1, ", "v := 0#1, ")
    for i, line in enumerate(out.splitlines(), 1):
        assert len(line) <= 100, ("C6", arm, i, len(line))
    assert spec.get("mutant") or (off + base_of(spec)) % (1 << 64) == slot_of(spec), (
        "VA is not the data slot", spec["name"])
    if "single" in spec:
        out = out.replace(name + "Start\n", name + "\n")
    return arm, out, emit

def render_store(src, spec):
    t = open(os.path.join(src, "IscStoreArm.lean")).read()
    name = spec["name"]; arm = name + "Arm"
    rn, rt, off = spec["rn"], spec["rt"], spec["off"]
    extra = {}
    if "single" in spec:
        word, form, operands, extra = single(spec)
        off = 0 if spec["single"] == "post" else int(extra["DISP"], 0)
    else:
        form, operands = "StrImmU", f"imm12 := {off // 8}#12"
        assert off % 8 == 0 and off // 8 < 4096 and rt != 31
        word = 0xf9000000 | ((off // 8) << 10) | (rn << 5) | rt
    assert int(spec["words"][0], 16) == word, ("spec word 0 is not the STR", hex(word))
    bs = " ".join("%#04x#8" % ((word >> (8 * i)) & 0xff) for i in range(4))
    asm = "str x%d, [%s, #%#x]" % (rt, "sp" if rn == 31 else "x%d" % rn, off)
    a = t.index("@[expose]"); b = t.index("/-! ## The arm -/")
    body = t[a:b].rstrip() + "\n"
    body = body.replace("namespace IsaWitness.Release.Export.IscStoreArm",
                        "namespace IsaWitness.Release.Export." + arm)
    body = body.replace("IscVarW", name).replace("0x08#8 0xa0#8 0x00#8 0xf9#8", bs)
    body = body.replace("0xf900a008#32", "%#010x#32" % word).replace("va140", "vaOff")
    va = (off + base_of(spec)) % (1 << 64)
    body = body.replace("`str x8, [x0, #0x140]`", "`%s`" % asm).replace("0x140", "%#x" % va)
    if spec.get("va"):   # real-VA state: memory `b`, the real PC (gen_vstate)
        body = c6code(va_pc(body.replace(name + ".byteC", name + ".b"), spec))
    fields = ("\n/-- The fields of `%#010x`. -/\n"
              "def fieldsW : Forms.LoadStore.%s.Fields :=\n"
              "  { v := 1#1, %s, Rn := %d#5, Rt := %d#5 }\n"
              % (word, form, operands, rn, rt))
    imports = "".join(l + "\n" for l in t.split("\n") if l.startswith("public import"))
    imports = imports.replace("IscVarWStart", name + "Start")
    head = ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" + imports +
            "/-!\n# `%s`: the arm start at the generated state `%s.stS` (`%s`)\n\n"
            "GENERATED by `gen_arm.py` (D2305 D1, kind `synthesized`): do not edit.\n-/\n\n"
            % (arm, name, asm))
    out = head + body + fields + "\nend IsaWitness.Release.Export.%s\n" % arm
    out = out.replace("Forms.LoadStore.StrImmU", "Forms.LoadStore." + form)
    emit = {"FORMNS": "IsaWitness.Forms.Impl.Forms.LoadStore." + form, "A": arm,
            "START": "startW", "HW": "hwW", "CODE": "codeW", "CLS": "clsW", "FIELDS": "fieldsW",
            "HNU": "hnuW", "WRITABLE": "writableW", "S": name, "WORD": "%#010x" % word,
            "B0": "%#04x" % (word & 0xff), "B1": "%#04x" % ((word >> 8) & 0xff),
            "B2": "%#04x" % ((word >> 16) & 0xff), "B3": "%#04x" % (word >> 24),
            "KS": "[4525, 4526, 4527]", "DSZ": 64, "RN": rn, "RT": rt, "OFF": "%#x" % off,
            "PC": "%#x" % pc_of(spec), "ASM": asm, "VA": "%#x" % ((off + base_of(spec)) % (1 << 64))}
    if extra:
        from emit import c6
        out = c6(out.replace(asm, extra["ASM"]))
        emit.update(extra)
        if extra["DSZ"] == 32:
            out = out.replace("v := 1#1, ", "v := 0#1, ")
    for i, line in enumerate(out.splitlines(), 1):
        assert len(line) <= 100, ("C6", arm, i, len(line))
    assert spec.get("mutant") or (off + base_of(spec)) % (1 << 64) == slot_of(spec), (
        "VA is not the data slot", spec["name"])
    if "single" in spec:
        out = out.replace(name + "Start\n", name + "\n")
    return arm, out, emit

# Ph1.4 pair families: the hand arm-start block (hw/code/cls/start, and for stores the write
# checks) is copied with its state renamed to the generated one; the instruction is the block's.
# `ldpB` is the `P` block with the word and form substituted (LDP offset at `sp`).
PAIRS = {
    "ldpPost": dict(src="IscLoadArms.lean", a="/-! ## `P`", b="/-! ## The arms -/",
                    head_a="@[expose]", head_b="open IsaWitness.Release.Export.ReadReadyView in",
                    st="IscVarP", ns="IscLoadArms", word=0xa8c12408, form="LdpPost",
                    asm="ldp x8, x9, [x0], #16",
                    fields="{ sf := 1#1, imm7 := 2#7, Rt2 := 9#5, Rn := 0#5, Rt := 8#5 }",
                    names=dict(START="startP", HW="hwP", CODE="codeP", CLS="clsP"),
                    imports=["IscLoadArms"], ks="[4473]"),
    "ldpB": dict(src="IscLoadArms.lean", a="/-! ## `P`", b="/-! ## The arms -/",
                 head_a="@[expose]", head_b="open IsaWitness.Release.Export.ReadReadyView in",
                 st="IscVarP", ns="IscLoadArms", word=0xa94127e8, form="LdpOffset",
                 asm="ldp x8, x9, [sp, #0x10]",
                 fields="{ sf := 1#1, imm7 := 2#7, Rt2 := 9#5, Rn := 31#5, Rt := 8#5 }",
                 subst=[(0xa8c12408, "LdpPost")],
                 names=dict(START="startP", HW="hwP", CODE="codeP", CLS="clsP"),
                 imports=["IscLoadArms"], ks="[4473]"),
    "ldpX": dict(src="IscLoadArms.lean", a="/-! ## `P`", b="/-! ## The arms -/",
                 head_a="@[expose]", head_b="open IsaWitness.Release.Export.ReadReadyView in",
                 st="IscVarP", ns="IscLoadArms", word=0xa9412408, form="LdpOffset",
                 asm="ldp x8, x9, [x0, #0x10]",
                 fields="{ sf := 1#1, imm7 := 2#7, Rt2 := 9#5, Rn := 0#5, Rt := 8#5 }",
                 subst=[(0xa8c12408, "LdpPost")],
                 names=dict(START="startP", HW="hwP", CODE="codeP", CLS="clsP"),
                 imports=["IscLoadArms"], ks="[4473]"),
    # D2376 V2g (irqwitness): a card ldp word (lessThanBit word 1), for the aborting SynLdpA
    "ldpC": dict(src="IscLoadArms.lean", a="/-! ## `P`", b="/-! ## The arms -/",
                 head_a="@[expose]", head_b="open IsaWitness.Release.Export.ReadReadyView in",
                 st="IscVarP", ns="IscLoadArms", word=0xa940a809, form="LdpOffset",
                 asm="ldp x9, x10, [x0, #8]",
                 fields="{ sf := 1#1, imm7 := 1#7, Rt2 := 10#5, Rn := 0#5, Rt := 9#5 }",
                 subst=[(0xa8c12408, "LdpPost")],
                 names=dict(START="startP", HW="hwP", CODE="codeP", CLS="clsP"),
                 imports=["IscLoadArms"], ks="[4473]"),
    "stpPre": dict(src="IscStoreSp.lean", a="/-! ## `Wd`", b="/-- **Joint", head_a="@[expose]",
                   head_b="/-! ## `Wd`", st="IscVarWd", ns="IscStoreSp", word=0xa9bc27e8,
                   form="StpPre", asm="stp x8, x9, [sp, #-0x40]!",
                   fields="{ sf := 1#1, imm7 := 0x78#7, Rt2 := 9#5, Rn := 31#5, Rt := 8#5 }",
                   subst=[(0xa99427e8, "StpPre")],
                   names=dict(START="startWd", HW="hwWd", CODE="codeWd", CLS="clsWd",
                              HNU="hnuWd", WRITABLE="writableWd", VAW="va140Wd"),
                   ks="[]"),
    "stpOff": dict(src="IscStpArms.lean", a="/-! ## `Wa`", b="/-! ## `Wb`", head_a="@[expose]",
                   head_b="/-! ## `Wa`", st="IscVarWa", ns="IscStpArms", word=0xa9042408,
                   form="StpOffset", asm="stp x8, x9, [x0, #0x40]",
                   fields="{ sf := 1#1, imm7 := 8#7, Rt2 := 9#5, Rn := 0#5, Rt := 8#5 }",
                   subst=[(0xa9142408, "StpOffset")],
                   names=dict(START="startWa", HW="hwWa", CODE="codeWa", CLS="clsWa",
                              HNU="hnuWa", WRITABLE="writableWa", VAW="va140Wa"),
                   ks="[]"),
    # reviewer-2 MED-1: the other writeback branch of each pair form
    "ldpPostSp": dict(src="IscLoadArms.lean", a="/-! ## `P`", b="/-! ## The arms -/",
                      head_a="@[expose]",
                      head_b="open IsaWitness.Release.Export.ReadReadyView in",
                      st="IscVarP", ns="IscLoadArms", word=0xa8c17bfd, form="LdpPost",
                      asm="ldp x29, x30, [sp], #16",
                      fields="{ sf := 1#1, imm7 := 2#7, Rt2 := 30#5, Rn := 31#5, Rt := 29#5 }",
                      subst=[(0xa8c12408, "LdpPost")],
                      names=dict(START="startP", HW="hwP", CODE="codeP", CLS="clsP"),
                      imports=["IscLoadArms"], ks="[4473]"),
    "stpPreX": dict(src="IscStoreSp.lean", a="/-! ## `Wd`", b="/-- **Joint", head_a="@[expose]",
                    head_b="/-! ## `Wd`", st="IscVarWd", ns="IscStoreSp", word=0xa9842428,
                    form="StpPre", asm="stp x8, x9, [x1, #0x40]!",
                    fields="{ sf := 1#1, imm7 := 8#7, Rt2 := 9#5, Rn := 1#5, Rt := 8#5 }",
                    subst=[(0xa99427e8, "StpPre")],
                    names=dict(START="startWd", HW="hwWd", CODE="codeWd", CLS="clsWd",
                               HNU="hnuWd", WRITABLE="writableWd", VAW="va140Wd"),
                    ks="[]"),
}

def c6code(text):
    """C6 for code lines: break at the last top-level space before column 99 (as `emit.c6`),
    the rest indented 4 deeper."""
    out = []
    for l in text.split("\n"):
        while len(l) > 100:
            ind = len(l) - len(l.lstrip())
            cut, depth = -1, 0
            for j, ch in enumerate(l[:99]):
                depth += ch in "([{⟨"
                depth -= ch in ")]}⟩"
                if ch == " " and j > ind and depth <= 0:
                    cut = j
            assert cut > ind, ("C6: no break", l)
            out.append(l[:cut])
            l = " " * (ind + 4) + l[cut + 1:]
        out.append(l)
    return "\n".join(out)


def wbytes(word):
    return " ".join("%#04x#8" % ((word >> (8 * i)) & 0xff) for i in range(4))

def render_pair(src, spec):
    k = PAIRS[spec["pair"]]
    t = open(os.path.join(src, k["src"])).read()
    name = spec["name"]; arm = name + "Arm"; word = k["word"]
    assert int(spec["words"][0], 16) == word, ("spec word 0 is not the block's", hex(word))
    a = t.index(k["head_a"]); b = t.index(k["head_b"])
    setup = t[a:b].replace("namespace IsaWitness.Release.Export." + k["ns"],
                           "namespace IsaWitness.Release.Export." + arm)
    a = t.index(k["a"]); b = t.index(k["b"], a)
    if k["b"].startswith("/--"):
        pass
    blk = t[a:b].rstrip() + "\n"
    old_word, old_form = k.get("subst", [(word, k["form"])])[0]
    blk = blk.replace(wbytes(old_word), wbytes(word)).replace("%#010x#32" % old_word,
                                                              "%#010x#32" % word)
    blk = blk.replace("Forms.LoadStore.%s." % old_form, "Forms.LoadStore.%s." % k["form"])
    blk = blk.replace(k["st"], name)
    blk = re.sub(r"`(ldp|stp) [^`]*`", "`%s`" % k["asm"], blk)
    setup = setup.replace(k["st"], name)
    if spec.get("va"):   # real-VA state: memory `b`, the real PC and write VA (gen_vstate)
        blk = va_pc(blk.replace(name + ".byteC", name + ".b"), spec)
        setup = va_pc(setup.replace(name + ".byteC", name + ".b"), spec)
        if "VAW" in k["names"]:   # the hand store blocks write at 0x140 (= dlo)
            assert spec["dlo"] == 0x140, spec["name"]
            blk = re.sub(r"\b0x140\b", "%#x" % slot_of(spec), blk)
    setup = re.sub(r"/-- The fields of `0x[0-9a-f]+` \([^)]*\)\. -/\ndef \w+ : "
                   r"Forms\.LoadStore\.\w+\.Fields :=\n  \{[^}]*\}\n\n", "", setup)
    fields = ("\n/-- The fields of `%#010x`. -/\n"
              "def fieldsP : Forms.LoadStore.%s.Fields :=\n  %s\n" % (word, k["form"], k["fields"]))
    if "imports" in k:
        imports = "public import IsaWitness.Release.Export.%sStart\n" % name + "".join(
            "public import IsaWitness.Release.Export.%s\n" % m for m in k["imports"])
    else:
        imports = "".join(l + "\n" for l in t.split("\n") if l.startswith("public import"))
        imports = imports.replace(k["st"] + "Start", name + "Start")
    head = ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" + imports +
            "/-!\n# `%s`: the arm start at the generated state `%s.stS` (`%s`)\n\n"
            "GENERATED by `gen_arm.py` (D2305 D1, kind `synthesized`): do not edit.\n-/\n\n"
            % (arm, name, k["asm"]))
    title = "# `%s`: the arm start at the generated state `%s.stS` (`%s`)" % (arm, name, k["asm"])
    if len(title) > 100:
        head = head.replace(title, "# `%s`: the arm start at the generated state `%s.stS`\n(`%s`)"
                            % (arm, name, k["asm"]))
    out = head + setup.rstrip() + "\n\n" + blk + fields + \
        "\nend IsaWitness.Release.Export.%s\n" % arm
    wrapped = []
    for l in out.split("\n"):   # C6: wrap a long doc/comment line (the asm text grew) at a space
        while len(l) > 100 and l.lstrip().startswith(("/-", "--", "`", "(")):
            cut = l.rfind(" ", 0, 100)
            wrapped.append(l[:cut])
            l = l[cut + 1:]
        wrapped.append(l)
    out = c6code("\n".join(wrapped))
    for i, l in enumerate(out.split("\n"), 1):
        assert len(l) <= 100, ("C6", arm, i, len(l))
    emit = dict(k["names"])
    emit.update({"FORMNS": "IsaWitness.Forms.Impl.Forms.LoadStore." + k["form"], "A": arm,
                 "FIELDS": "fieldsP", "S": name, "WORD": "%#010x" % word,
                 "B0": "%#04x" % (word & 0xff), "B1": "%#04x" % ((word >> 8) & 0xff),
                 "B2": "%#04x" % ((word >> 16) & 0xff), "B3": "%#04x" % (word >> 24),
                 "PC": "%#x" % pc_of(spec), "ASM": k["asm"], "KS": k["ks"],
                 "WVA": "%#x" % slot_of(spec)})
    for key in ("valname", "valname2", "dlo"):
        if key in spec:
            emit[key.upper()] = spec[key]
    if spec.get("va"):
        emit["DLO"] = "%#x" % slot_of(spec)
    return arm, out, emit

if __name__ == "__main__":
    src, spec, outd = sys.argv[1], json.load(open(sys.argv[2])), sys.argv[3]
    arm, out, emit = render(src, spec)
    open(os.path.join(outd, arm + ".lean"), "w").write(out)
    json.dump(emit, open(os.path.join(outd, arm + ".emit.json"), "w"), indent=1)
    print(arm)
