/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.LocFrame.Copy

-- CORE: the overlap relation of register locations is exact for disjointness.
/-!
# Disjointness of register locations

`Loc.copy_frame`: copying a location never changes a location it does not overlap (`Loc.overlaps`). This is what
lets footprints and read sets be compared through `Loc.overlaps` (schema v2.3.1b, F3).
-/
