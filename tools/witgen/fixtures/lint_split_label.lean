-- witgen gate.py lint NEGATIVE fixture (reviewer-2 LOW-A): a label split over lines with a
-- named constant predicate, and no ..._nonconst theorem. Must FAIL lint (exit 1).
def noMem : Nat → Prop := fun _ => False
abbrev labS : Lab :=
  { pub := rebuildLocs,
    pubMem := noMem }
