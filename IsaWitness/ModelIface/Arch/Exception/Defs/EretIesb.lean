module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
@[expose] public noncomputable section
noncomputable section

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EretIesb` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EretIesb`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

set_option autoImplicit false

/-- Ordinary AArch64 exception return, including configurations with IESB and DoubleFault. -/
public def Iesb.EretCtx (spsr : BitVec 64) (s : State) : Prop :=
  Query (HaveAArch64 ()) s true ∧
  s.regs.PSTATE.nRW = 0#1 ∧
  s.regs.PSTATE.EL ≠ 0#2 ∧
  spsr.getLsbD 4 = false ∧
  (Query (HaveTME ()) s false ∨ s.regs.TSTATE.depth = 0) ∧
  ∃ ss, QueryD (SecurityStateAtEL s.regs.PSTATE.EL) s ss

end IsaWitness.Std.Exception
