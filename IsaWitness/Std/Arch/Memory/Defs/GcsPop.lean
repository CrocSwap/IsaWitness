module
public import IsaWitness.Std.Kit.Memory.Internal.GcsPush
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Model.Run
public import IsaWitness.Std.Model.Agree

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.GcsPop` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.GcsPop`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Memory

set_option autoImplicit false

def el0GcsPtr (r : Regs) : BitVec 64 :=
  _get_GCSPR_EL0_Type_PTR (Register.GCSPR_EL0.get r) +++ 0#3

def advanceEl0GcsRegs (r : Regs) : Regs :=
  Register.GCSPR_EL0.set
    (Sail.BitVec.updateSubrange (Register.GCSPR_EL0.get r) 63 3
      (Sail.BitVec.extractLsb (BitVec.addInt (el0GcsPtr r) 8) 63 3)) r

def advanceGcsPointer : SailM Unit := do
  let ptr ← GetCurrentGCSPointer ()
  SetCurrentGCSPointer (BitVec.addInt ptr 8)

-- CORE: the masked GCSPR pointer keeps the low bits. GetCurrentGCSPointer
-- draws its unused initial value once after a successful pop.
end IsaWitness.Std.Memory
