module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

set_option autoImplicit false

namespace IsaWitness.Std.Mem.ExclusiveMonitor

noncomputable section

/-- The monitor's untagged access descriptor, alignment check, and translation. -/
def addressCheck {α : Type} (kind : MemOp) (address : BitVec 64) (size : Int)
    (next : AddressDescriptor → SailM α) : SailM α := do
  let acc ← CreateAccDescExLDST kind false false
  let aligned := IsAligned__1 address size
  let alignmentFault ← (if !aligned then AArch64_UnalignedAccessFaults acc address size
    else pure false : SailM Bool)
  if alignmentFault then
    let fault ← AlignmentFault acc
    AArch64_Abort address fault
  let descriptor ← AArch64_TranslateAddress address acc aligned size
  next descriptor

/-- Set the flag before checking the address. A translation fault descriptor by
itself does not abort this call. Errors produced by the check still propagate. -/
def setMonitor (address : BitVec 64) (size : Int) : SailM Unit := do
  writeReg Register.__ExclusiveMonitorSet true
  addressCheck .MemOp_LOAD address size (fun _ => pure ())

/-- Take the local draw. Take the global draw only if a shareable local check passes. -/
def passAt (descriptor : AddressDescriptor) : SailM Bool := do
  let localPass ← undefined_bool_at (← occLabel 1680) ()
  if localPass && (descriptor.memattrs.shareability != .Shareability_NSH) then
    undefined_bool_at (← occLabel 1679) ()
  else pure localPass

/-- A fault descriptor aborts the STXR monitor check before either draw. -/
def passMonitor (address : BitVec 64) (size : Int) : SailM Bool := do
  addressCheck .MemOp_STORE address size fun descriptor => do
    if IsFault descriptor then
      AArch64_Abort address descriptor.fault
    passAt descriptor

end

end IsaWitness.Std.Mem.ExclusiveMonitor
