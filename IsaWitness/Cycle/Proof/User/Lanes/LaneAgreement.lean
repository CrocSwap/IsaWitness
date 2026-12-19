/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.EpilogueConditions
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Cycle.Interface.UserSimdStruct

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Agreement of the user register projections outside the listed SIMD destinations. -/
def LaneAgree (visited : List (Fin 32)) (a b : UserRegs) : Prop :=
  { a with vlow := b.vlow } = b ∧ ∀ j, j ∉ visited → a.vlow j = b.vlow j

/-- A fault arose at an actual memory read, before the corresponding register write.
The destinations in the successful prefix may repeat. -/
def LaneFault (targets : List (Fin 32)) (a : UserRegs) (u : State) : Prop :=
  ∃ prior i rest, targets = prior ++ i :: rest ∧ LaneAgree prior a (projRegs u) ∧
    CycleEpilogueReady u ∧
    ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧
      projRegs u = projRegs r

end IsaWitness.Cycle.Proof.User.Lanes
