/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserReadOpenV3Defs
public import IsaWitness.Release.Export.UserReadGates

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

theorem ReadOpenV3.toReadOpenV2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [mr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts]
    [su : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    (o : ReadOpenV3) : ReadOpenV2 where
  walkV3 := o.walkV3
  walkV2 := o.walkV2
  singleV3 := o.singleV3
  singleV2 := o.singleV2
  readExec := o.readExec
  align := readAlign
  endian := readEndian
  flat := o.flat
  disjoint := o.disjoint

end IsaWitness.Std.Leak.TypedMem
