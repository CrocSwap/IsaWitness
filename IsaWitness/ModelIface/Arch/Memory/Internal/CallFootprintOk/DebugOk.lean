/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.DebugFreeLeaves

/-!
# `CallFootprintOk.DebugOk`: OK-path `DebugEq` preservation through `AArch64_CheckDebug`

Proves `OkInv (DebugEq b₀ w₀ c₀)` (when `b₀ ≠ -1`, `w₀ ≠ -1`, `c₀ ≠ -1`) for the 13-function
debug-check chain rooted at `AArch64_CheckDebug`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem ctxMatchRange_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (ContextMatchingBreakpointRange ()) := by
  unfold ContextMatchingBreakpointRange
  ok_inv [numBreakpointsImpl_okInv hb hw hc, numCtxBreakpointsImpl_okInv hb hw hc]

theorem isCtxMatchBP_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (IsContextMatchingBreakpoint n) := by
  unfold IsContextMatchingBreakpoint
  ok_inv [ctxMatchRange_okInv hb hw hc]

theorem selfHostedExt_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (SelfHostedExtendedBPWPEnabled ()) := by
  unfold SelfHostedExtendedBPWPEnabled
  ok_inv [numBreakpointsImpl_okInv hb hw hc, numWatchpointsImpl_okInv hb hw hc,
    haveEL_dbg3, el2Enabled_dbg3]

theorem isBPEnabled_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Nat) :
    OkInv (DebugEq b₀ w₀ c₀) (IsBreakpointEnabled n) := by
  unfold IsBreakpointEnabled
  ok_inv [selfHostedExt_okInv hb hw hc, haltOnBPWP_dbg3, edscr2Read_dbg3]

theorem isWPEnabled_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Nat) :
    OkInv (DebugEq b₀ w₀ c₀) (IsWatchpointEnabled n) := by
  unfold IsWatchpointEnabled
  ok_inv [selfHostedExt_okInv hb hw hc, haltOnBPWP_dbg3, edscr2Read_dbg3]

theorem reservedBPType_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Int) (bt2 : BitVec 1) (bt : BitVec 4) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_ReservedBreakpointType n bt2 bt) := by
  unfold AArch64_ReservedBreakpointType
  ok_inv [numBreakpointsImpl_okInv hb hw hc, numCtxBreakpointsImpl_okInv hb hw hc,
    isCtxMatchBP_okInv hb hw hc, haveEL_dbg3, haveV82Debug_dbg3, haveVirtHostExt_dbg3,
    haveAArch32EL_dbg3, haveFeatABLE_dbg3, undefConstraint_dbg3, c27bConstrainBP_dbg3,
    unknownBit_dbg3, unknownBits_dbg3]

theorem bpValueMatch_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Int) (va : BitVec 64) (linked_to isbp : Bool) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_BreakpointValueMatch n va linked_to isbp) := by
  unfold AArch64_BreakpointValueMatch
  ok_inv [numBreakpointsImpl_okInv hb hw hc, numCtxBreakpointsImpl_okInv hb hw hc,
    isCtxMatchBP_okInv hb hw hc, ctxMatchRange_okInv hb hw hc,
    isBPEnabled_okInv hb hw hc, reservedBPType_okInv hb hw hc,
    haveRME_dbg3, haveEL_dbg3, haveAArch32_dbg3, haveAArch32EL_dbg3, have16bitVMID_dbg3,
    haveV82Debug_dbg3, haveVirtHostExt_dbg3, havev8p9Debug_dbg3, el2Enabled_dbg3,
    elUsingAArch32_dbg3, usingAArch32_dbg3, isInHost_dbg3, currentSecState_dbg3,
    vttbrEL2Read_dbg3, debugAddrTop_dbg3, undefConstraint_dbg3, constrainBool_dbg3,
    unknownBit_dbg3, unknownBits_dbg3]

theorem stateMatch_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (ssc : BitVec 2) (ssce hmc : BitVec 1) (pxc : BitVec 2) (linked : Bool) (linked_n : Int)
    (isbp : Bool) (va : BitVec 64) (acc : AccessDescriptor) :
    OkInv (DebugEq b₀ w₀ c₀)
      (AArch64_StateMatch ssc ssce hmc pxc linked linked_n isbp va acc) := by
  unfold AArch64_StateMatch
  ok_inv [numBreakpointsImpl_okInv hb hw hc, isCtxMatchBP_okInv hb hw hc,
    ctxMatchRange_okInv hb hw hc, isBPEnabled_okInv hb hw hc, bpValueMatch_okInv hb hw hc,
    haveRME_dbg3, haveEL_dbg3, haveAArch32_dbg3, haveAArch32EL_dbg3, have16bitVMID_dbg3,
    el2Enabled_dbg3, elUsingAArch32_dbg3, isInHost_dbg3, vttbrEL2Read_dbg3,
    undefConstraint_dbg3, checkValidStateMatch_dbg3, constrainInt_dbg3, unknownBit_dbg3,
    unknownBits_dbg3]

theorem bpMatch_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_BreakpointMatch n va acc sz) := by
  unfold AArch64_BreakpointMatch
  ok_inv [numBreakpointsImpl_okInv hb hw hc, isBPEnabled_okInv hb hw hc,
    bpValueMatch_okInv hb hw hc, stateMatch_okInv hb hw hc,
    haveEL_dbg3, haveAArch32_dbg3, el2Enabled_dbg3, pcRead_dbg3,
    debugAddrTop_dbg3, undefConstraint_dbg3,
    constrainBool_dbg3, unknownBit_dbg3, unknownBits_dbg3]

theorem wpMatch_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (n : Nat) (va : BitVec 64) (sz : Int) (acc : AccessDescriptor) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_WatchpointMatch n va sz acc) := by
  unfold AArch64_WatchpointMatch
  ok_inv [numWatchpointsImpl_okInv hb hw hc, isWPEnabled_okInv hb hw hc,
    bpValueMatch_okInv hb hw hc, stateMatch_okInv hb hw hc,
    wpByteMatch_dbg3, haveEL_dbg3, el2Enabled_dbg3, undefConstraint_dbg3, constrainBool_dbg3]

theorem checkBP_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_CheckBreakpoint f va acc sz) := by
  unfold AArch64_CheckBreakpoint
  ok_inv [numBreakpointsImpl_okInv hb hw hc, bpMatch_okInv hb hw hc,
    s1TransRegime1_dbg3, elUsingAArch32_dbg3, usingAArch32_dbg3, haltOnBPWP_dbg3, halt_dbg3]

theorem checkWP_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_CheckWatchpoint f va acc sz) := by
  unfold AArch64_CheckWatchpoint
  ok_inv [numWatchpointsImpl_okInv hb hw hc, wpMatch_okInv hb hw hc,
    s1TransRegime1_dbg3, elUsingAArch32_dbg3, haltOnBPWP_dbg3, halt_dbg3]

theorem checkDebug_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (AArch64_CheckDebug va acc sz) := by
  unfold AArch64_CheckDebug
  ok_inv [checkWP_okInv hb hw hc, checkBP_okInv hb hw hc,
    undefSecState_dbg3, noFault1_dbg3, currentSecState_dbg3, genDebugExcFrom_dbg3,
    genDebugExc_dbg3, haltOnBPWP_dbg3]

end IsaWitness.Std.Mem.CallFootprintOk
