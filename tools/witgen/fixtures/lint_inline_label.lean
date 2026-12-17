-- witgen gate.py lint NEGATIVE fixture (reviewer-2 LOW-A residual): an anonymous label literal
-- passed inline in a witness term. Must FAIL lint (exit 1).
theorem w_inline : SLow { lab := { pub := rebuildLocs,
    pubMem := fun p => p < 4 }, sinv := fun _ => p0 } s s := slow0
