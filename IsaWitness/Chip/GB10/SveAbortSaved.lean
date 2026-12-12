/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteReturn
public import IsaWitness.Chip.GB10.SveTrapFlags

namespace IsaWitness.Chip.GB10
open Sail ArmFull IsaWitness.Std
set_option autoImplicit false

/-- A byte abort saves the instruction address and retains all four flags,
including when the exception hook appends a fault event. -/
public theorem sve_abort_saved {addr : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace addr a r z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = r._PC ∧
    z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
    z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V :=
  ⟨(sve_abort_return trace).2,sve_trap_flags (.inr ⟨addr,a,trace⟩)⟩

end IsaWitness.Chip.GB10
