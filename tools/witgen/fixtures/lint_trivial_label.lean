-- witgen gate.py lint NEGATIVE fixture (reviewer-2 LOW-2): every label below must FAIL lint.
-- Run: python3 tools/witgen/gate.py lint tools/witgen/fixtures/lint_trivial_label.lean (exit 1).
abbrev lab0 : Lab := { pub := [], pubMem := fun _ => False }
abbrev labE : Lab := { pub := [], pubMem := pubK }
abbrev labF : Lab := { pub := rebuildLocs, pubMem := fun (_ : Nat) => False }
