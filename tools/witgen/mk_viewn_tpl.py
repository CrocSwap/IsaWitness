"""D2286 Ph1 A2: derive the `viewN` / `viewBN` witness templates (LineCert.LdstUViewN, any width
and sign) from the reviewed `viewW` / `viewBW` ones, and write them into ldstu.tpl.json.
Per instance: @SUF@ (name suffix), @DSZ@, @REGSZ@, @SG@ (Lean Bool), @NB@ (= dbytes DSZ), and
@EXPECT@ (the loaded 64-bit value, decided as `val@SUF@`)."""
import json, sys
p = sys.argv[1]; t = json.load(open(p))
K = "IsaWitness.Forms.Impl.LdstKit"
LOW = '''/-- `dbytes @DSZ@` is `@NB@`. -/
private theorem nb@SUF@ : @K@.dbytes @DSZ@ = @NB@ := rfl

/-- The low `@NB@` bytes of `@VALNAME@` are those of its low `dbytes @DSZ@ * 8` bits. -/
private theorem low@SUF@ : ∀ i, i < @NB@ → @S@.@VALNAME@.extractLsb' (8 * i) 8 =
    (@S@.@VALNAME@.setWidth (@K@.dbytes @DSZ@ * 8)).extractLsb' (8 * i) 8 := by
  decide +kernel

/-- The value this instance loads (`loadVal @DSZ@ @REGSZ@ @SG@`): `@EXPECT@`. -/
theorem val@SUF@ : @K@.loadVal @DSZ@ @REGSZ@ @SG@
    (Sail.BitVec.castWidth (@S@.@VALNAME@.setWidth (@K@.dbytes @DSZ@ * 8))) = @EXPECT@#64 := by
  decide +kernel
'''.replace("@K@", K)
def derive(src, sec, claim_w, claim_n, rn):
    s = t[src]
    a = s.index("/-- The low four bytes"); b = s.index("/-- **D2189 joint witness")
    s = s[:a] + LOW + "\n" + s[b:]
    reps = [("section " + sec, "section ViewN@SUF@"), ("end " + sec, "end ViewN@SUF@"),
            ("private theorem hypVW", "private theorem hypVN@SUF@"),
            (":= hypVW", ":= hypVN@SUF@"),
            ("theorem w_%s :" % claim_w, "theorem w_%s@SUF@ :" % claim_n),
            ("`LineCert.%s`" % claim_w, "`LineCert.%s` (`@SUF@`)" % claim_n),
            ("(Rn : BitVec 5) (off : BitVec 64) (d : BitVec 32),",
             "(dsz : Nat) (_ : Nat) (_ : Bool) (Rn : BitVec 5)\n"
             "        (off : BitVec 64) (d : BitVec (%s.dbytes dsz * 8))," % K),
            (" + off) 4 = true ∧", " + off) (%s.dbytes dsz) = true ∧" % K),
            ("∀ i < 4, Translate.el0ReadByte? u",
             "∀ i < %s.dbytes dsz, Translate.el0ReadByte? u" % K),
            ("ldrW, seeL, %s, @OFF@#64,\n    (@S@.@VALNAME@.setWidth 32)," % rn,
             "ldrW, seeL, @DSZ@, @REGSZ@, @SG@, %s, @OFF@#64,\n"
             "    (@S@.@VALNAME@.setWidth (%s.dbytes @DSZ@ * 8))," % (rn, K)),
            ("(@VA@ + i) (by omega)).1.trans",
             "(@VA@ + i) (by rw [nb@SUF@] at hi; omega)).1.trans"),
            ("(page8 i (by omega)).trans (low4 i hi)",
             "(page8 i (by rw [nb@SUF@] at hi; omega)).trans\n"
             "          (low@SUF@ i (by rw [nb@SUF@] at hi; exact hi))")]
    for o, n in reps:
        assert s.count(o) >= 1, (src, o)
        s = s.replace(o, n)
    assert "low4" not in s and "hypVW" not in s, src
    return s
t["viewN"] = derive("viewW", "ViewW", "loadBinds_of_view_w", "loadBinds_of_view_n", "@RN@#5")
t["viewBN"] = derive("viewBW", "ViewW", "loadBindsB_of_view_w", "loadBindsB_of_view_n", "31#5")
json.dump(t, open(p, "w"), indent=0)
print("viewN/viewBN written")
