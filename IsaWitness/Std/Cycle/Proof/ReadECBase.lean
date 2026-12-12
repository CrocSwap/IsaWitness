/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadFrameEC
public import IsaWitness.Std.Cycle.Proof.DataAbortEC
public import IsaWitness.Std.Cycle.Proof.ReadSuccessAgreement
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem readExclusive_ec {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (args : ExclReadArgs s va n acc c) :
    ReadFrameEC s va n acc := by
  obtain ⟨scope,gpr,ex,rcw,mem,little,width,back⟩ := args
  exact exclusiveMemRead_normal_or_fault_with_terminal scope gpr ex rcw mem little width back
    (abort_ec_terminal h (by rw [gpr]; rfl))

end
end IsaWitness.Std.Cycle.Proof
