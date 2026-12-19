/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesReadV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadOpen

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


theorem ReadOpen.asContract (o : ReadOpen) : ReadContract DescDisjoint where
  walkV3 := o.walkV3
  walkV2 := o.walkV2
  singleV3 := o.singleV3
  singleV2 := o.singleV2
  readExec := o.readExec
  controls := o.controls
  memory := o.memory
  same := o.same
  align := o.align
  endian := o.endian
  flat := o.flat
  disjoint := o.disjoint

end IsaWitness.Std.Leak.TypedMem
