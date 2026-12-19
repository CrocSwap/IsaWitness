/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1.Bytes
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start storeAcc)
set_option autoImplicit false

/-- Bit 54 selects an address outside the configured EL0 translation range. -/
def va : BitVec 64 := 0x0040000000000000
def u : State :=
  { start with regs := { start.regs with SP_EL0 := va, _P := Vector.replicate 16 1 } }
def acc := accSVEV2 .MemOp_LOAD false true false storeAcc u.regs

def first : State :=
  let p : SailM (BitVec 8) := do
    let _ ← undefined_Constraint (← PreSail.occLabel 1640) ()
    undefined_bitvector_at (← PreSail.occLabel 1641) 8
  match p u with | .ok _ s => s | _ => u

def cut : State :=
  let p : SailM (BitVec 8) := do
    let _ ← undefined_Constraint (← PreSail.occLabel 1640) ()
    let _ ← undefined_bitvector_at (← PreSail.occLabel 1641) 8
    undefined_bitvector_at (← PreSail.occLabel 1631) 8
  match p u with | .ok _ s => s | _ => u

def response := AArch64_TranslateAddress va acc true 1 cut

def desc : AddressDescriptor :=
  match response with | .ok ad _ => ad | _ => default

def pre : State :=
  match response with | .ok _ s => s | _ => u

def returned : Bool :=
  match response with | .ok _ _ => true | _ => false

end IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
end
