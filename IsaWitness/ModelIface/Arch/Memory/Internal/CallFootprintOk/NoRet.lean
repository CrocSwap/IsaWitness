/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
import IsaWitness.ModelIface.Core.Tools.NoReturn

/-!
# `CallFootprintOk.NoRet`: `NeverReturns` for error-only subtrees of `Mem_read` / `Mem_read__1`

Proves `SuccessFrame.NeverReturns` for the error-only exception and transaction-fail paths
reachable from `Mem_read` and `Mem_read__1` (`AArch64_TakeException`, `AArch64_Abort`,
`AArch32_Abort`, `FailTransaction`), so OK-path register-frame proofs can discharge those branches
without framing their error-path register writes (`TSTATE`, `MDSCR_EL1`, etc.).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame
open IsaWitness.Std.Kit.Tools.NoReturn

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

source_no_return takeExc_noRet : fun (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) => AArch64_TakeException el rec ret off

set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.Std.Mem.CallFootprintOk.takeExc_noRet" in
source_no_return abort_noRet :
  fun (va : BitVec 64) (fault : FaultRecord) => AArch64_Abort va fault

set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.Std.Mem.CallFootprintOk.takeExc_noRet" in
source_no_return a32Abort_noRet :
  fun (va : BitVec 32) (fault : FaultRecord) => AArch32_Abort va fault

source_no_return failTx_noRet :
  fun (cause : TMFailure) (retry : Bool) => FailTransaction cause retry

end IsaWitness.Std.Mem.CallFootprintOk
