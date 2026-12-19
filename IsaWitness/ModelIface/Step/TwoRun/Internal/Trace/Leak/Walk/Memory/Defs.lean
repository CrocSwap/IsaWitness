/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

abbrev ReadState := SequentialState Regs oracleChoiceSource

abbrev Request (n : Nat) :=
  Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type

def afterRead {n : Nat} (req : Request n) (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  let ev := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  { s with events := s.events.push ev }

abbrev WriteRequest (n : Nat) :=
  Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) arm_acc_type

end
