/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Kit.Memory.Internal.MpamEL0

@[expose] public section

-- CORE: the access descriptor of an EL0 general-purpose access, as a program.
/-!
# The access descriptor of an EL0 general-purpose access, as a program (schema v2.4, F2)

At EL0, on a state whose security encoding is valid and that runs in AArch64, `CreateAccDescGPR` is one draw of a
whole `AccessDescriptor` at site 769 (six of its fields stay the draw's, see `Memory/AccDesc`), a register-dependent
list of value-unused draws (`accSites`: the security state and MPAM computations), and a pure record built from the
registers (`accGPR0`). `accGPRProg` is that program in continuation form (`choose`, `skip`, `peek`); its run equals
the model's (`createAccDescGPR_run`, `accGPRProg_run`). The descriptor's kind (`acctype`, `read`, `write`, `acqsc`,
`relsc`, `exclusive`, `atomicop`, ...) is kept field by field, so a memory call sees exactly the model's descriptor.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

/-- The drawn descriptor at site 769 from state `s`. -/
def adDraw (s : State) : AccessDescriptor :=
  match undefined_AccessDescriptor (nextLabel 769 s) () (bumpState 769 s) with
  | .ok v _ => v
  | .error _ _ => default

/-- The TME transactional flag. -/
def tmeFlag (r : Regs) : Bool := featureAt r .FEAT_TME && ((Register.TSTATE.get r).depth >b 0)

/-- The descriptor's access level. -/
def accEL (privileged : Bool) (r : Regs) : BitVec 2 := if (!privileged) = true then EL0 else r.PSTATE.EL

/-- The descriptor of an EL0 general-purpose access, from the draw `D`. -/
def accGPR0 (memop : MemOp) (nontemporal privileged tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  accGPR memop nontemporal tagchecked D (accEL privileged r) (security0 r) (mpamGPR0 r) (tmeFlag r)

/-- The value-unused draws after the descriptor draw. -/
def accSites (r : Regs) : List Nat := security0Sites r ++ mpamGPR0Sites r

/-- `CreateAccDescGPR` at EL0 as a program: the draw, the value-unused draws, then the descriptor. -/
def accGPRProg (memop : MemOp) (nontemporal privileged tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip accSites (.peek (accGPR0 memop nontemporal privileged tagchecked D) k)

end

end IsaWitness.Std.Mem
