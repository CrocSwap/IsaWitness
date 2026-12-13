module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

/-! Typed successful prefixes of EL0 GPR and AdvSIMD memory programs.
A failing final access is handled separately. Each single carries its actual
alignment argument, which may differ from the alignment of a split half. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
@[expose] public section

/-- One single-copy quantity, after any splitting. A read-modify-write
descriptor can satisfy both directions. -/
structure Access (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (write : Bool) : Prop where
  el0 : acc.el = EL0
  release : Rel2.isReleaseAccType acc
  direction : (if write then acc.write else acc.read) = true
  width : SizeOK size
  page : va.toNat % 4096 + size ≤ 4096

/-- The actual physical interval stays in range and off both MMIO regions. -/
def OffMMIO (ad : AddressDescriptor) (size : Nat) : Prop :=
  ad.paddress.address.toNat + size ≤ 2^56 ∧
    ∀ i < size, Translate.isMMIO (ad.paddress.address.toNat + i) = false

/-- No register-only or bookkeeping step can append a memory event or change tags. -/
structure Unchanged (s t : State) : Prop where
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  events : t.events = s.events

inductive SingleStep (s t : State) : Prop where
  | read {va : BitVec 64} {size : Nat} {acc : AccessDescriptor} {aligned pair : Bool}
      {v : BitVec (size * 8)} (h : Access va size acc false)
      (hr : AArch64_MemSingle_read__1 va size acc aligned pair s = .ok v t)
  | write {va : BitVec 64} {size : Nat} {acc : AccessDescriptor} {aligned pair : Bool}
      {v : BitVec (size * 8)} (h : Access va size acc true)
      (hr : AArch64_MemSingle_set__1 va size acc aligned pair v s = .ok () t)

inductive Step (s t : State) : Prop where
  | single (h : SingleStep s t)
  | pure (h : Unchanged s t) (hr : t.regs = s.regs)
  | user (h : Unchanged s t) (fp : Footprint) (g : Regs → Regs)
      (frame : fp.Frames g) (userOnly : ∀ l ∈ fp, isUserContentFootprintLoc l = true)
      (hr : t.regs = g s.regs)
  | see (h : Unchanged s t) (k : Int) (hr : t.regs = Register.SEE.set k s.regs)
  | setExclusive {va : BitVec 64} {n : Nat} (width : SizeOK n)
      (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t)
  | exclusivePass {va : BitVec 64} {n : Nat} {pass : Bool} (width : SizeOK n)
      (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok pass t)

/-- Successful prefixes only. Atomic operations and DC ZVA have separate summaries. -/
inductive Reach : State → State → Prop where
  | refl (s : State) : Reach s s
  | step {s u t : State} (h : Step s u) (tail : Reach u t) : Reach s t

end
end IsaWitness.Std.Leak.TypedMem
