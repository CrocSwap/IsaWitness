"""D2305 D1.1: synthesized-state generator (prototype).

Renders a 3-module state family <Name>.lean / <Name>Sys.lean / <Name>Start.lean from the
IscVarL (read-only page) or IscVarW (EL0-writable page) family, varying only data:
  code words at 0x48 (PC), one data slot (8 bytes at `dlo`, value `val`; with `val2`, a second
  8 bytes `val2` at `dlo + 8`, for pairs), the GPRs, SP_EL0.
D2442 single transfers use one state module instantiating shared SynCore proofs.
The other families keep the three template modules.

usage: gen_state.py <srcdir> <spec.json> <outdir>
spec = {"name": "SynLdr1", "rw": false, "words": ["0xf9400408", ...], "doc": "...",
        "valname": "dataV", "valdoc": "...", "dlo": 8, "val": "0x12e964", "gpr": {"9": "0x5a"}}
"""
import json, os, sys

def once(t, a, b):
    assert t.count(a) == 1, ("template anchor not unique/absent", a[:60], t.count(a))
    return t.replace(a, b)

def single_state(main, fam, sp, vec):
    """Instantiate shared system proofs. Only the page and operand facts depend on this spec."""
    head = main[:main.index("/-- Physical memory")]
    head = head[:head.index("public import")] + (
        "public import IsaWitness.Release.Export.SynCorePage\n") + head[head.index("/-!"):]
    rw = "true" if fam == "IscVarW" else "false"
    fields = """@[instance_reducible] def inputs : SynCore.Input where
  pageByte := pageByte
  gpr := #v[%s]
  sp := %s
  writable := %s

def stS : State := @SynCore.stS inputs
def byteC : PhysMem := @SynCore.byteC inputs

theorem mem : memOf stS = byteC := @SynCore.mem inputs

theorem cfgAt_low (i : Nat) (hi : i < 0x180) : cfgAt stS (BitVec.ofNat 64 i) = cfgAt stS 0#64 :=
  @SynCore.cfgAt_low_F inputs ⟨i, hi⟩

theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (pageByte i) ∧
      (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome :=
  @SynCore.readByte_F inputs ⟨i, hi⟩

theorem normalLeaf (i : Nat) (hi : i < 0x180) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stS (BitVec.ofNat 64 i) :=
  @SynCore.normalLeaf_F inputs ⟨i, hi⟩

open IsaWitness.Std.Cycle.Proof

theorem chip : ChipPremises stS := @SynCore.chip inputs
theorem maintained : OsMaintainedPremises stS := @SynCore.maintained inputs
theorem cfgScope : CfgScope stS := @SynCore.cfgScope inputs
theorem seeReset_stS : seeReset stS = stS := @SynCore.seeReset_stS inputs
theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun stS :=
  @SynCore.entryRun inputs
theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP stS := @SynCore.userP inputs
theorem emu : ModelEmulatorOff stS := @SynCore.emu inputs
theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stS = some acc ∧
    Translate.InScope stS stS.regs._PC acc c ∧ c.oaBits < 56 :=
  @SynCore.cfg0 inputs
theorem readDescDisjoint : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint stS :=
  @SynCore.readDescDisjoint inputs

""" % (vec, sp, rw)
    regs = main[main.index("theorem pc"):main.index("/-- The per-byte")]
    return head + fields + regs + "end IsaWitness.Release.Export." + fam + "\n"


def render(src, spec):
    if spec.get("va"):   # D2286 A7: real VAs on W2b's tree tables
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import gen_vstate
        return gen_vstate.render(src, spec)
    fam = "IscVarW" if spec.get("page_rw", spec["rw"]) else "IscVarL"
    name = spec["name"]
    main = open(os.path.join(src, fam + ".lean")).read()
    sys_ = open(os.path.join(src, fam + "Sys.lean")).read()
    start = open(os.path.join(src, fam + "Start.lean")).read()
    words = spec["words"]
    assert 1 <= len(words) and 0x48 + 4 * len(words) <= 0x180, "code must fit [0x48, 0x180)"
    cend = 0x48 + 4 * len(words)
    dlo = spec["dlo"]
    dhi = dlo + (16 if spec.get("val2") else 8)
    assert (dhi <= 0x48 or dlo >= cend) and dhi <= 0x180 and dlo >= 0, "data slot overlap"
    # Module doc (between the first "/-!" and its "-/").
    a = main.index("/-!"); b = main.index("-/", a) + 2
    main = main[:a] + "/-!\n" + spec["doc"].rstrip("\n") + "\n-/" + main[b:]
    # Code words.
    a = main.index("/-- The 57 code words"); b = main.index("  | _ => 0#32\n", a)
    body = "".join("  | %d => %s#32\n" % (i, w) for i, w in enumerate(words))
    main = main[:a] + ("/-- The %d code words at `0x48`, in order. -/\n"
                       "def iscWord : Nat → BitVec 32\n") \
        % len(words) + body + main[b:]
    # Data slot.
    a = main.index("/-- The saved LR of the seal")
    b = main.index("\n", main.index("def sealLR")) + 1
    vdef = "/-- %s -/\ndef %s : BitVec 64 := %s#64\n" % (
        spec["valdoc"], spec["valname"], spec["val"])
    if spec.get("val2"):
        vdef += "\n/-- %s -/\ndef %s : BitVec 64 := %s#64\n" % (
            spec["val2doc"], spec["valname2"], spec["val2"])
    main = main[:a] + vdef + main[b:]
    a = main.index("/-- The code page's bytes"); b = main.index("def pageByte")
    vals = ("`%s`, `%s`" % (spec["valname"], spec["valname2"]) if spec.get("val2")
            else "`%s`" % spec["valname"])
    main = main[:a] + ("/-- The code page's bytes: %s at `%#x..%#x`, the words little-endian at\n"
                       "`0x48..%#x`, else zero. -/\n") % (vals, dlo, dhi - 1, cend - 1) \
        + main[b:]
    sec = ("  else if %#x ≤ o ∧ o < %#x then %s.extractLsb' ((o - %#x) * 8) 8\n"
           % (dlo + 8, dlo + 16, spec["valname2"], dlo + 8) if spec.get("val2") else "")
    main = once(main, "  if 8 ≤ o ∧ o < 16 then sealLR.extractLsb' ((o - 8) * 8) 8\n",
                ("  if %#x ≤ o ∧ o < %#x then %s.extractLsb' ((o - %#x) * 8) 8\n"
                 % (dlo, dlo + 8, spec["valname"], dlo) if dlo else
                 "  if o < 8 then %s.extractLsb' (o * 8) 8\n" % spec["valname"]) + sec)
    main = once(main, "  else if 0x48 ≤ o ∧ o < 0x12c then\n",
                "  else if 0x48 ≤ o ∧ o < %#x then\n" % cend)
    # GPRs.
    gpr = {int(k): v for k, v in spec.get("gpr", {}).items() if int(v, 0) != 0}
    if gpr or "single" in spec:
        assert all(0 <= k < 31 for k in gpr)
        items = ["%s#64" % gpr.get(i, "0") for i in range(31)]
        rows = [", ".join(items[j:j + 6]) for j in range(0, 31, 6)]
        vec = ",\n        ".join(rows)
        main = once(main, "      _PC := 0x48#64\n",
                    "      _PC := 0x48#64\n      gpr := #v[%s]\n" % vec)
        a = main.index("/-- Every GPR is 0"); b = main.index("theorem x30")
        b = main.index("\n", b) + 1
        facts = "".join("theorem x%d : stS.regs.gpr[%d] = %s#64 := by decide +kernel\n"
                        % (i, i, gpr.get(i, "0")) for i in sorted(set(gpr) | {0, 1, 30}))
        main = main[:a] + "/-- The GPRs: as set by the generator, else 0. -/\n" + facts + main[b:]
    if spec.get("sp"):
        assert int(spec["sp"], 0) % 16 == 0, "SP must be 16-aligned (spBad)"
        main = once(main, "      _PC := 0x48#64\n",
                    "      _PC := 0x48#64\n      SP_EL0 := %s#64\n" % spec["sp"])
    out = {}
    modules = [("", main), ("Sys", sys_), ("Start", start)]
    if "single" in spec:
        sp = spec["sp"] + "#64" if spec.get("sp") else "W11.st.regs.SP_EL0"
        modules = [("", single_state(main, fam, sp, vec))]
    for suf, t in modules:
        t = t.replace(fam, name)
        for i, l in enumerate(t.split("\n"), 1):
            assert len(l) <= 100, ("C6", name + suf, i, len(l))
        out[name + suf] = t
    return out

if __name__ == "__main__":
    src, spec, outd = sys.argv[1], json.load(open(sys.argv[2])), sys.argv[3]
    for k, v in render(src, spec).items():
        open(os.path.join(outd, k + ".lean"), "w").write(v)
        print(k)
