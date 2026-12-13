/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame

@[expose] public section

-- CORE: register-footprint projections for the source projection prover.

/-!
# `source_footprint_frame`: projection frames for register footprints

`source_footprint_frame name : fun args => f args using proj` is `source_projection_frame` where a
write premise the
prover cannot close by unfolding (`proj (stateOf (writeReg R v s)) = proj s`) is closed by
`footprint_write`: the
projection's own definition and every `Footprint` constant are unfolded, the write is reduced to
`R.set v s.regs`,
and `footprint_frame_ext` (location/register laws, then register-map extensionality) finishes. So a
projection such as
`fun s => Footprint.restore fp D s.regs` (or a definition of one) is kept by every write to a
location of `fp`,
bank elements and whole fields alike, with no per-register leaf lemma. Writes outside `fp` still
refuse.
-/

namespace IsaWitness.Std.Kit.Tools.FootprintProjection

/-- A footprint-projection write premise: unfold the state map of the write, then `footprint_frame`.
-/
macro "footprint_write" : tactic => `(tactic| focus
    try simp only [IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, ArmFull.writeReg,
      Sail.ConcurrencyInterfaceV1.PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
          EStateM.modifyGet]
    footprint_frame_ext)

/-- `source_projection_frame` with footprint write premises (`footprint_write`). -/
macro "source_footprint_frame " name:ident " : " input:term " using " projection:term : command =>
  `(set_option isawitness.sourceFrame.writeTactic "footprint_write" in
    source_projection_frame $name : $input using $projection)

end IsaWitness.Std.Kit.Tools.FootprintProjection
