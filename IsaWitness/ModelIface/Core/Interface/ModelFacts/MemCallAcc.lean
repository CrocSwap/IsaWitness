module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc ([F], D641)

The success-path `accInputs` frames of the six memory calls (v10 `Cycle/Proof/S3CallsQLSFrames1/2`),
restated as a Prop class; field names are the v10 theorem names. Proved in
`Core.P.MemCallAcc.<field>`; the instance is in `Core.Export.ModelFacts`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
open IsaWitness.Std.Cycle.Proof.S3CallsQ (accInputs)
set_option autoImplicit false

/-- The six success-path frames over `accInputs` (D641). -/
class IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts : Prop where
  memRead_ok_accInputs : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (Mem_read va size acc)
  memReadP_ok_accInputs : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (p : Bool),
    SuccessFrame.Preserves accInputs (Mem_read__1 va size acc p)
  memSet_ok_accInputs : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (v : BitVec (size * 8)), SuccessFrame.Preserves accInputs (Mem_set va size acc v)
  memSetP_ok_accInputs : ∀ (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (p : Bool)
    (v : BitVec (size * 8)), SuccessFrame.Preserves accInputs (Mem_set__1 va size acc p v)
  setExclusive_ok_accInputs : ∀ (va : BitVec 64) (size : Int),
    SuccessFrame.Preserves accInputs (AArch64_SetExclusiveMonitors va size)
  exclusivePass_ok_accInputs : ∀ (va : BitVec 64) (size : Int),
    SuccessFrame.Preserves accInputs (AArch64_ExclusiveMonitorsPass va size)
