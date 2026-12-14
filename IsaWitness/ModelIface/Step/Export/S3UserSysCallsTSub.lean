/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.HintSimple
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.Trap7
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.SysRegFp
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.WaitWfe
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.WaitWfi

/-! # Export `[X]` for `ModelIface.Step.S3UserSysCallsTSub.Facts` (D1059) -/

namespace IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
set_option autoImplicit false

public theorem facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3UserSysCallsTSub.Facts where
  sysTrap7_receipt := sysTrap7_receipt_pf
  userSysRead_step := fun hT24 hT07 hEl3 hI r t => by
    cases r with
    | nzcv => exact userSysRead_nzcv_step hI t
    | tpidr_el0 => exact userSysRead_tpidr_step hT24 hI t
    | tpidrro_el0 => exact userSysRead_tpidrro_step hT24 hI t
    | dczid_el0 => exact userSysRead_dczid_step hT24 hI t
    | fpcr => exact userSysRead_fpcr_step hT07 hEl3 hI t
    | fpsr => exact userSysRead_fpsr_step hT07 hEl3 hI t
  userSysWrite_step := fun hT24 hT07 hEl3 hI r hw t => by
    cases r with
    | nzcv => exact userSysWrite_nzcv_step hI t
    | tpidr_el0 => exact userSysWrite_tpidr_step hT24 hI t
    | tpidrro_el0 => cases hw
    | dczid_el0 => cases hw
    | fpcr => exact userSysWrite_fpcr_step hT07 hEl3 hI t
    | fpsr => exact userSysWrite_fpsr_step hT07 hEl3 hI t
  hint_simple_step := fun h h1 h2 h3 h4 h5 hI =>
    hint_simple_step_pf h h1 h2 h3 h4 h5 hI
  hint_wfe_step := fun hEd {_} hWd {_ _ _ _} hI hE hDone12 hEl3 =>
    hintWfePlainE3_stepOK hWd hI hEd hE hDone12 hEl3 (Sail.Int.shiftl 1 64)
  hint_wfi_step := fun hEd {_} hWd {_ _ _ _} hI hE hDone12 hEl3 =>
    hintWfiPlainE3_stepOK hWd hI hEd hE hDone12 hEl3 (Sail.Int.shiftl 1 64)

end IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub
