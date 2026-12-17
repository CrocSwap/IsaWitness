"""reviewer-2 MED-2 (range review): the single load/store templates used @OFF@ (the immediate)
also as the target VA, which equals it only at base 0. Addresses become @VA@ = base + offset
(gen_arm emits it from the spec's base register); @OFF@ stays the immediate."""
import json, re, sys
P = sys.argv[1]
t = json.load(open(P))
R = {
    "load": [
        ("    @OFF@#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (@OFF@ + i) := by",
         "    @VA@#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (@VA@ + i) := by", 1),
        ("rd64 @RN@#5 s0.regs + @OFF@#64 = @OFF@#64 := by", "rd64 @RN@#5 s0.regs + @OFF@#64 = @VA@#64 := by", 1),
        ("rw [show (@OFF@#64 : BitVec 64) = 0#64 + @OFF@#64 from rfl, @A@.@VAOFF@]", "rw [va8 i]", 2),
        ("@S@.readByte (@OFF@ + i)", "@S@.readByte (@VA@ + i)", None),
        ("@S@.normalLeaf (@OFF@ + i)", "@S@.normalLeaf (@VA@ + i)", None),
        ("@S@.pageByte (@OFF@ + i)", "@S@.pageByte (@VA@ + i)", None),
        ("el0ReadByte? st (@OFF@#64 + BitVec.ofNat 64 i)", "el0ReadByte? st (@VA@#64 + BitVec.ofNat 64 i)", 1),
    ],
    "view": [("@S@.readByte (@OFF@ + i)", "@S@.readByte (@VA@ + i)", 1)],
    "viewW": [("@S@.readByte (@OFF@ + i)", "@S@.readByte (@VA@ + i)", 1)],
    "store": [("KitStore.storeVA @RN@#5 @OFF@#64 st.regs = @OFF@#64 := by",
               "KitStore.storeVA @RN@#5 @OFF@#64 st.regs = @VA@#64 := by", 1)],
}
for k, reps in R.items():
    s = t[k]
    for a, b, n in reps:
        c = s.count(a)
        assert c and (n is None or c == n), (k, a, c)
        s = s.replace(a, b)
    t[k] = s
json.dump(t, open(P, "w"), indent=0)
for k in R:
    for m in re.finditer(r"@OFF@", t[k]):
        print(k, "::", t[k][max(0, m.start() - 50):m.start() + 30].replace("\n", " / "))
