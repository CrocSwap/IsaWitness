/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Gen
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Cone.C011
/-! `WalkDisj.Gen.f : TTWWriteReadLog (f ...)` for positions 12000 <= i < 13000 of the callee-first
call order of `ArmFull.Functions.__TopLevel` (D2702 1c(i)). -/

set_option Elab.async false
set_option maxRecDepth 100000

#wr_direct_range ArmFull.Functions.__TopLevel 12000 13000
