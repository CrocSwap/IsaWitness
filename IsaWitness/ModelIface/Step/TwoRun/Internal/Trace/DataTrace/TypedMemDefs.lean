/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.Cycle.Interface.UserDataTraceV2
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def isReleaseAccType (acc : AccessDescriptor) : Prop :=
  acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD
namespace Rel2
def isReleaseAccType (acc : AccessDescriptor) : Prop :=
  IsaWitness.Std.Leak.isReleaseAccType acc ∧ acc.ss = .SS_NonSecure ∧ acc.transactional = false ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
    acc.a32lsmd = false
end Rel2
def SizeOK (size : Nat) : Prop := size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16
def NormalWB (m : MemoryAttributes) : Prop :=
  m.memtype = .MemType_Normal ∧ m.inner.attrs = MemAttr_WB ∧ m.outer.attrs = MemAttr_WB
namespace TypedMem
structure Access (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (write : Bool) : Prop where
  el0 : acc.el = EL0
  release : Rel2.isReleaseAccType acc
  direction : (if write then acc.write else acc.read) = true
  width : SizeOK size
  page : va.toNat % 4096 + size ≤ 4096

def OffMMIO (ad : AddressDescriptor) (size : Nat) : Prop :=
  ad.paddress.address.toNat + size ≤ 2^56 ∧
    ∀ i < size, Translate.isMMIO (ad.paddress.address.toNat + i) = false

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

end TypedMem

end IsaWitness.Std.Leak
