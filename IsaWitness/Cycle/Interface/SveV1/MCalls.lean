/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public section
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std.SveV1
open Cycle Cycle.Proof UserView
set_option autoImplicit false

/-- The SVE extension is restricted to ordinary single-byte calls. -/
def byteQ (u : State) (n : Nat) (acc : AccessDescriptor) (store : Bool) : Prop :=
  n = 1 ∧ acc.acctype = .AccessType_SVE ∧ acc.write = store ∧ acc.read = !store ∧
  acc.atomicop = false ∧ acc.rcw = false ∧ acc.exclusive = false ∧
  acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧
  (acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure) ∧
  (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
  acc.tagaccess = false ∧ acc.a32lsmd = false

def PartTakenQV3 {α : Type} (u : State) : Call α → Prop
  | .mem (.read va n acc) => PartTakenQ u (.mem (.read va n acc)) ∨ byteQ u n acc false
  | .mem (.write va n acc v) => PartTakenQ u (.mem (.write va n acc v)) ∨ byteQ u n acc true
  | c => PartTakenQ u c

def SveByteCall : {α : Type} → Mem.Call α → Prop
  | _, .read _ n acc => n = 1 ∧ acc.el = EL0 ∧ acc.acctype = .AccessType_SVE
  | _, .write _ n acc _ => n = 1 ∧ acc.el = EL0 ∧ acc.acctype = .AccessType_SVE
  | _, _ => False

end IsaWitness.Std.SveV1
