/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.SimdControlFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak

theorem read_eight_ok {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 64}
    (run : Mem_read__2 va 8 acc false false s = .ok v t) :
    Mem_read va 8 acc s = .ok v t := by
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl,
    ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, run,
    Sail.BitVec.castWidth_eq]


theorem read_eight_error {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {e : Sail.Error exception} (run : Mem_read__2 va 8 acc false false s = .error e t) :
    Mem_read va 8 acc s = .error e t := by
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl,
    ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, run]


end IsaWitness.Std.Leak
