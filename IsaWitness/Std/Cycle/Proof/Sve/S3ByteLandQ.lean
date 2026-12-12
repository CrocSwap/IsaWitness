/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQ
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgWDefs

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Extend precisely the ordinary read/write arms. The SIMD release
alternative remains available, as in the closed configuration bound. -/
def LandByteQ : ∀ {α : Type}, State → Call α → Prop
  | _, u, .mem (.read va n acc) => PartTakenQ u (.mem (.read va n acc)) ∨ SveByteReadQ u n acc
  | _, u, .mem (.write _ n acc _) =>
    WriteArgsV2 u.regs.PSTATE.EL (Mem.security0 u.regs) (Mem.tmeFlag u.regs) n acc ∨ SveByteWriteQ u n acc
  | _, u, c => PartTakenQ u c

def CensusEncQSve {α : Type} (u : State) (c : Call α) : Prop :=
  (NoDefectQ u c → LandByteQ u c) ∧ EncQ u c

end
end IsaWitness.Std.Cycle.Proof
