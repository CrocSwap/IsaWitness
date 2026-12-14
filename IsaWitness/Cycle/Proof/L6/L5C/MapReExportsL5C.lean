/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6SimdStruct
public import IsaWitness.Cycle.Interface.L6MemFetch
public import IsaWitness.Cycle.Interface.L6Routes
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.Cycle.Proof.L6.L2.ErrorOrder

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `MapReExportsL5C` — 8 map-only A40 re-exports (D1126) -/

namespace IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

abbrev A40EntryOffset := @IsaWitness.Std.Release.EntryOffset
abbrev A40EntryHostPC := @IsaWitness.Std.Release.EntryHostPC
abbrev A40SvcHost := @IsaWitness.Std.Release.SvcHost
abbrev A40ErrorOrder := @IsaWitness.Std.Cycle.Proof.ErrorOrder
abbrev A40PartTakenTerm := @IsaWitness.Std.Cycle.Proof.PartTakenTerm
abbrev A40ProgReturns := @IsaWitness.Cycle.Proof.L6.L2.Prog.Returns
abbrev A40ProgErrorQuiet := @IsaWitness.Cycle.Proof.L6.L2.Prog.ErrorQuiet
abbrev A40LaneTripleOutcome := @IsaWitness.Std.Cycle.Proof.LaneTripleOutcome

end IsaWitness.Cycle.Proof.L6.L5C
