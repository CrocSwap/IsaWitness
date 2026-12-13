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

/-- The success-path frames over `accInputs`: the six D641 calls, then the lane-c follow-up calls
(64-byte load/store, PAC auth, alignment abort). -/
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
  load64B_ok_accInputs : ∀ (va : BitVec 64) (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (MemLoad64B va acc)
  store64B_ok_accInputs : ∀ (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (MemStore64B va v acc)
  store64BRet_ok_accInputs : ∀ (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (MemStore64BWithRet va v acc)
  authIA_ok_accInputs : ∀ (x y : BitVec 64) (c : Bool),
    SuccessFrame.Preserves accInputs (AuthIA x y c)
  authIB_ok_accInputs : ∀ (x y : BitVec 64) (c : Bool),
    SuccessFrame.Preserves accInputs (AuthIB x y c)
  authDA_ok_accInputs : ∀ (x y : BitVec 64) (c : Bool),
    SuccessFrame.Preserves accInputs (AuthDA x y c)
  authDB_ok_accInputs : ∀ (x y : BitVec 64) (c : Bool),
    SuccessFrame.Preserves accInputs (AuthDB x y c)
  alignmentFault_ok_accInputs : ∀ (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (AlignmentFault acc)
  abort_ok_accInputs : ∀ (va : BitVec 64) (f : FaultRecord),
    SuccessFrame.Preserves accInputs (AArch64_Abort va f)
  /-- The run of the `alignmentAbort` exception call (`Base.Interface.FormSchema`). -/
  alignmentAbort_ok_accInputs : ∀ (va : BitVec 64) (acc : AccessDescriptor),
    SuccessFrame.Preserves accInputs (do let f ← AlignmentFault acc; AArch64_Abort va f)
