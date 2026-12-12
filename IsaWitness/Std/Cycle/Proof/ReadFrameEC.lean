/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Release.Boundary.Defs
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

/-- A successful read preserves registers. A failed read records a lower-level data abort. -/
@[expose] def ReadFrameEC (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
  ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24

end
end IsaWitness.Std.Cycle.Proof
