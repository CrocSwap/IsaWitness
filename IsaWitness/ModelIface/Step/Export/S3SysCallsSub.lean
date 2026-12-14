/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysCallsSub
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.TrapReceipt
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Unalloc
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.SysOpsWCall
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.RctxRestrict
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.GcsSysl

/-! # Export `[X]` for `ModelIface.Step.S3SysCallsSub.Facts` (D1029) -/

namespace IsaWitness.ModelIface.Step.Export.S3SysCallsSub
open IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false

public theorem facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3SysCallsSub.Facts where
  sysTrap024_receipt := sysTrap024_receipt_pf
  read128_step := fun hIw hTrap => sysRegRead128_closed hIw hTrap
  write128_step := fun hIw hTrap => sysRegWrite128_closed hIw hTrap
  instr128_step := fun hIw hTrap => sysInstr128_closed hIw hTrap
  instr_step := fun hIw hTrap hEoi hg op0 op1 crn crm op2 t ht himp
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hNoGva h12 h13 h14 h15 hNoGzva =>
    sysInstr_step hIw hTrap hEoi hg op0 op1 crn crm op2 t ht himp
      (fun el => opsWe_cfpRctx hTrap hEoi el _ _ _ _ _ t ht)
      (fun el => opsWe_dvpRctx hTrap hEoi el _ _ _ _ _ t ht)
      (fun el => opsWe_cppRctx hTrap hEoi el _ _ _ _ _ t ht)
      h1
      (fun el => opsWe_cospRctx hTrap hEoi el _ _ _ _ _ t ht)
      h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (fun hc => absurd hc hNoGva)
      h12 h13 h14 h15
      (fun hc => absurd hc hNoGzva)
  instrR_step := fun hIw hTrap hEoi hg => sysInstrR_step hIw hTrap hEoi hg

end IsaWitness.ModelIface.Step.Export.S3SysCallsSub
