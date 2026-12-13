/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EretIesb
import IsaWitness.ModelIface.Arch.Exception.Defs.EretIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

set_option autoImplicit false

public theorem Iesb.eretCtx_iff (spsr : BitVec 64) (s : State) :
    Iesb.EretCtx spsr s ↔
      Query (HaveAArch64 ()) s true ∧
      s.regs.PSTATE.nRW = 0#1 ∧
      s.regs.PSTATE.EL ≠ 0#2 ∧
      spsr.getLsbD 4 = false ∧
      (Query (HaveTME ()) s false ∨ s.regs.TSTATE.depth = 0) ∧
      ∃ ss, QueryD (SecurityStateAtEL s.regs.PSTATE.EL) s ss := by
  unfold Iesb.EretCtx
  rfl

public theorem EretCtx.iesb {spsr : BitVec 64} {s : State} (ctx : EretCtx spsr s)
    (haveA64 : Query (HaveAArch64 ()) s true) :
    Iesb.EretCtx spsr s :=
  (Iesb.eretCtx_iff spsr s).mpr ⟨haveA64, ctx.fromA64, ctx.el_ne0, ctx.toA64, ctx.noTx,
      ctx.secState⟩

end IsaWitness.Std.Exception

