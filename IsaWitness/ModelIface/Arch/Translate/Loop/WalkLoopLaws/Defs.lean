module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.WalkLoopBodies
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies

/-! Definitions of `IsaWitness.Std.Arch.Translate.Loop.WalkLoopLaws` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Loop.WalkLoopLaws`). -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Loop.WalkLoopLaws
open IsaWitness.Std.Translate.Loop.WalkLoopBodies
set_option autoImplicit false
set_option maxHeartbeats 100000
abbrev Result (N : Nat) := FaultRecord × AddressDescriptor × TTWState × BitVec N
abbrev S1Retry (N : Nat) := Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × BitVec N
    × Bool × FaultRecord × BitVec 2 × TTWState
abbrev S1Table (N : Nat) := Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × Bool ×
    Bool × BitVec 2 × AddressDescriptor × TTWState
abbrev S2Retry (N : Nat) := FullAddress × BitVec N × DescriptorType × FaultRecord × BitVec N ×
    BitVec 2 × TTWState
abbrev S2Table (N : Nat) := FullAddress × BitVec N × DescriptorType × FaultRecord × BitVec 2 ×
    AddressDescriptor × TTWState

abbrev S1Stage := AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 ×
    BitVec 128 × Bool × Bool × TTWState
abbrev S2Stage := AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 × BitVec 128 × Bool ×
    TTWState

end IsaWitness.Std.Translate.Loop.WalkLoopLaws
