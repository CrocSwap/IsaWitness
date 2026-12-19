/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Proof.User.Effects.ErrorOrder

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `MapReExportsL5C` — 8 map-only A40 re-exports (D1126) -/

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

abbrev A40EntryOffset := @IsaWitness.Std.Release.EntryOffset
abbrev A40EntryHostPC := @IsaWitness.Std.Release.EntryHostPC
abbrev A40SvcHost := @IsaWitness.Std.Release.SvcHost
abbrev A40ErrorOrder := @IsaWitness.Std.Cycle.Proof.ErrorOrder
abbrev A40PartTakenTerm := @IsaWitness.Std.Cycle.Proof.PartTakenTerm
abbrev A40ProgReturns := @IsaWitness.Cycle.Proof.User.Effects.Prog.Returns
abbrev A40ProgErrorQuiet := @IsaWitness.Cycle.Proof.User.Effects.Prog.ErrorQuiet
abbrev A40LaneTripleOutcome := @IsaWitness.Std.Cycle.Proof.LaneTripleOutcome

end IsaWitness.Cycle.Proof.User.Syndrome
