/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull
import IsaWitness.ModelIface.Core.Tools.WalkLoops

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.WalkLoopBodies
expose_walk_loops ArmFull.Functions.AArch64_S1Walk as s1
expose_walk_loops ArmFull.Functions.AArch64_S2Walk as s2

abbrev S1Retry (N : Nat) :=
  Bool × ArmFull.FullAddress × BitVec N × ArmFull.DescriptorType × ArmFull.FaultRecord ×
    BitVec N × Bool × ArmFull.FaultRecord × BitVec 2 × ArmFull.TTWState

abbrev S1Table (N : Nat) :=
  Bool × ArmFull.FullAddress × BitVec N × ArmFull.DescriptorType × ArmFull.FaultRecord ×
    Bool × Bool × BitVec 2 × ArmFull.AddressDescriptor × ArmFull.TTWState
end IsaWitness.Std.Leak.WalkLoopBodies
