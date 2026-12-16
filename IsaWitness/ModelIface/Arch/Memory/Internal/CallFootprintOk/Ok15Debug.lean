/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15S1Full
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15DebugLeaves
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15MemLeavesA
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.Ok15MemLeavesB
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.DebugOkBase
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.OkInvTactic
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# : OK-path 19-loc register frame for  / 
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

omit hMF in
/-- State agrees with  on every register outside . -/
abbrev Out15Eq (s₀ s : State) : Prop := memOutside15 s = memOutside15 s₀

omit hMF in
theorem bankInt_of_out15 {s₀ s : State} (h : Out15Eq s₀ s) (k : Bank_Int)
    (hav : ∀ w ∈ memReadOkWrites15, w.overlaps (.bInt k) = false) :
    s.regs.bank_Int k = s₀.regs.bank_Int k := by
  have h1 := congrFun h ⟨.bInt k, hav⟩
  have h2 := congrArg (fun r => r.bank_Int k) h1
  simpa [memOutside15, outside, Loc.copy, RegMap.set] using h2

source_success_projection_frame havev8p9Debug_out15 :
  fun (u : Unit) => Havev8p9Debug u using memOutside15

source_success_projection_frame haveAArch32EL_out15 :
  fun (el : BitVec 2) => HaveAArch32EL el using memOutside15

theorem c27c_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (C27cEnsureDebugConfig ()) := by
  unfold C27cEnsureDebugConfig
  refine OkInv.bind_inv (OkInv.bind_inv (OkInv.of_preserves (havev8p9Debug_out15 ())) (fun b =>
    OkInv.ite_inv _ (OkInv.bind_inv (OkInv.of_preserves (haveAArch32EL_out15 EL1))
      (fun _ => OkInv.pure_inv _ _)) (OkInv.pure_inv _ _))) (fun w2 => ?_)
  have hskip : ∀ {α : Type} (r : RegisterRef Regs Int) (k rest : SailM α) (val : Int),
      (∀ s, Out15Eq s₀ s → r.get s.regs = val) → val ≠ -1 →
      OkInv (Out15Eq s₀) rest →
      OkInv (Out15Eq s₀)
        (EStateM.bind (readReg r) fun w => if ((w == -1) : Bool) then k else rest) := by
    intro α r k rest val hr hne hrest s v t hs h
    have hv : (val == -1) = false := beq_false_of_ne hne
    have hread : (readReg r : SailM Int) s = .ok val s := by
      change EStateM.Result.ok (r.get s.regs) s = .ok val s; rw [hr s hs]
    simp only [EStateM.bind, hread, hv, Bool.false_eq_true, ↓reduceIte] at h
    exact hrest s v t hs h
  have hchk : ∀ (r : RegisterRef Regs Int) (lo hi : Int),
      OkInv (Out15Eq s₀) (do
        if ((← do let a ← (( do readReg r ) : SailM Int); (pure (((a ≥b lo) : Bool)))) : Bool)
        then (do let b ← (( do readReg r ) : SailM Int); (pure (((b ≤b hi) : Bool))))
        else (pure false)) := fun r lo hi =>
    OkInv.bind_inv (OkInv.readReg_inv r) (fun _ =>
      OkInv.bind_inv (OkInv.pure_inv _ _) (fun _ => OkInv.ite_inv _
        (OkInv.bind_inv (OkInv.readReg_inv r) (fun _ => OkInv.pure_inv _ _))
        (OkInv.pure_inv _ _)))
  dsimp only
  refine hskip Register.NUM_BREAKPOINTS _ _ (s₀.regs.bank_Int .NUM_BREAKPOINTS)
    (fun s h => bankInt_of_out15 h .NUM_BREAKPOINTS (by decide)) hb ?_
  refine OkInv.bind_inv (hchk Register.NUM_BREAKPOINTS 2 _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine hskip Register.NUM_WATCHPOINTS _ _ (s₀.regs.bank_Int .NUM_WATCHPOINTS)
    (fun s h => bankInt_of_out15 h .NUM_WATCHPOINTS (by decide)) hw ?_
  refine OkInv.bind_inv (hchk Register.NUM_WATCHPOINTS 2 _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine OkInv.bind_inv (OkInv.readReg_inv _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine hskip Register.__num_ctx_breakpoints _ _ (s₀.regs.bank_Int .«__num_ctx_breakpoints»)
    (fun s h => bankInt_of_out15 h .«__num_ctx_breakpoints» (by decide)) hc ?_
  exact OkInv.bind_inv (hchk Register.__num_ctx_breakpoints 1 _) (fun _ => OkInv.assert_inv _ _)

theorem getNumBreakpoints_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (getNumBreakpoints ()) := by
  unfold getNumBreakpoints
  exact OkInv.bind_inv (c27c_out15_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem getNumWatchpoints_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (getNumWatchpoints ()) := by
  unfold getNumWatchpoints
  exact OkInv.bind_inv (c27c_out15_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem getNumCtxBreakpoints_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (getNumCtxBreakpoints ()) := by
  unfold getNumCtxBreakpoints
  exact OkInv.bind_inv (c27c_out15_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem numBreakpointsImpl_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (NumBreakpointsImplemented ()) := by
  unfold NumBreakpointsImplemented __IMPDEF_integer ImpDefInt
  simp only [beq_iff_eq, ↓reduceIte]
  exact getNumBreakpoints_out15_okInv hb hw hc

theorem numWatchpointsImpl_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (NumWatchpointsImplemented ()) := by
  unfold NumWatchpointsImplemented __IMPDEF_integer ImpDefInt
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  exact getNumWatchpoints_out15_okInv hb hw hc

theorem numCtxBreakpointsImpl_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) (n : Int) :
    OkInv (Out15Eq s₀) (NumContextAwareBreakpointsImplemented n) := by
  unfold NumContextAwareBreakpointsImplemented
  ok_inv [occLabel_out15, c27c_out15_okInv hb hw hc]

theorem ctxMatchRange_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (ContextMatchingBreakpointRange ()) := by
  unfold ContextMatchingBreakpointRange
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc,
    numCtxBreakpointsImpl_out15_okInv hb hw hc]

theorem isCtxMatchBP_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Int) :
    OkInv (Out15Eq s₀) (IsContextMatchingBreakpoint n) := by
  unfold IsContextMatchingBreakpoint
  ok_inv [occLabel_out15, ctxMatchRange_out15_okInv hb hw hc]

theorem selfHostedExt_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) :
    OkInv (Out15Eq s₀) (SelfHostedExtendedBPWPEnabled ()) := by
  unfold SelfHostedExtendedBPWPEnabled
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc,
    numWatchpointsImpl_out15_okInv hb hw hc,
    haveEL_out15, el2Enabled_out15]

theorem isBPEnabled_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Nat) :
    OkInv (Out15Eq s₀) (IsBreakpointEnabled n) := by
  unfold IsBreakpointEnabled
  ok_inv [occLabel_out15, selfHostedExt_out15_okInv hb hw hc, haltOnBPWP_out15, edscr2Read_out15]

theorem isWPEnabled_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Nat) :
    OkInv (Out15Eq s₀) (IsWatchpointEnabled n) := by
  unfold IsWatchpointEnabled
  ok_inv [occLabel_out15, selfHostedExt_out15_okInv hb hw hc, haltOnBPWP_out15, edscr2Read_out15]

theorem reservedBPType_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Int) (bt2 : BitVec 1) (bt : BitVec 4) :
    OkInv (Out15Eq s₀) (AArch64_ReservedBreakpointType n bt2 bt) := by
  unfold AArch64_ReservedBreakpointType
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc,
    numCtxBreakpointsImpl_out15_okInv hb hw hc,
    isCtxMatchBP_out15_okInv hb hw hc, haveEL_out15, haveV82Debug_out15, haveVirtHostExt_out15,
    haveAArch32EL_out15, haveFeatABLE_out15, undefConstraint_out15, c27bConstrainBP_out15,
    unknownBit_out15, unknownBits_out15]

theorem bpValueMatch_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Int) (va : BitVec 64) (linked_to isbp : Bool) :
    OkInv (Out15Eq s₀) (AArch64_BreakpointValueMatch n va linked_to isbp) := by
  unfold AArch64_BreakpointValueMatch
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc,
    numCtxBreakpointsImpl_out15_okInv hb hw hc,
    isCtxMatchBP_out15_okInv hb hw hc, ctxMatchRange_out15_okInv hb hw hc,
    isBPEnabled_out15_okInv hb hw hc, reservedBPType_out15_okInv hb hw hc,
    haveRME_out15, haveEL_out15, haveAArch32_out15, haveAArch32EL_out15, have16bitVMID_out15,
    haveV82Debug_out15, haveVirtHostExt_out15, havev8p9Debug_out15, el2Enabled_out15,
    elUsingAArch32_out15, usingAArch32_out15, isInHost_out15, currentSecState_out15,
    vttbrEL2Read_out15, debugAddrTop_out15, undefConstraint_out15, constrainBool_out15,
    unknownBit_out15, unknownBits_out15]

theorem stateMatch_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (ssc : BitVec 2) (ssce hmc : BitVec 1) (pxc : BitVec 2) (linked : Bool) (linked_n : Int)
    (isbp : Bool) (va : BitVec 64) (acc : AccessDescriptor) :
    OkInv (Out15Eq s₀)
      (AArch64_StateMatch ssc ssce hmc pxc linked linked_n isbp va acc) := by
  unfold AArch64_StateMatch
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc,
    isCtxMatchBP_out15_okInv hb hw hc,
    ctxMatchRange_out15_okInv hb hw hc, isBPEnabled_out15_okInv hb hw hc,
    bpValueMatch_out15_okInv hb hw hc,
    haveRME_out15, haveEL_out15, haveAArch32_out15, haveAArch32EL_out15, have16bitVMID_out15,
    el2Enabled_out15, elUsingAArch32_out15, isInHost_out15, vttbrEL2Read_out15,
    undefConstraint_out15, checkValidStateMatch_out15, constrainInt_out15, unknownBit_out15,
    unknownBits_out15]

theorem bpMatch_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (Out15Eq s₀) (AArch64_BreakpointMatch n va acc sz) := by
  unfold AArch64_BreakpointMatch
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc, isBPEnabled_out15_okInv hb hw hc,
    bpValueMatch_out15_okInv hb hw hc, stateMatch_out15_okInv hb hw hc,
    haveEL_out15, haveAArch32_out15, el2Enabled_out15, pcRead_out15,
    debugAddrTop_out15, undefConstraint_out15,
    constrainBool_out15, unknownBit_out15, unknownBits_out15]

theorem wpMatch_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (n : Nat) (va : BitVec 64) (sz : Int) (acc : AccessDescriptor) :
    OkInv (Out15Eq s₀) (AArch64_WatchpointMatch n va sz acc) := by
  unfold AArch64_WatchpointMatch
  ok_inv [occLabel_out15, numWatchpointsImpl_out15_okInv hb hw hc, isWPEnabled_out15_okInv hb hw hc,
    bpValueMatch_out15_okInv hb hw hc, stateMatch_out15_okInv hb hw hc,
    wpByteMatch_out15, haveEL_out15, el2Enabled_out15, undefConstraint_out15, constrainBool_out15]

theorem checkBP_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (Out15Eq s₀) (AArch64_CheckBreakpoint f va acc sz) := by
  unfold AArch64_CheckBreakpoint
  ok_inv [occLabel_out15, numBreakpointsImpl_out15_okInv hb hw hc, bpMatch_out15_okInv hb hw hc,
    s1TransRegime1_out15, elUsingAArch32_out15, usingAArch32_out15, haltOnBPWP_out15, halt_out15]

theorem writeReg_EDWAR_out15 (v : BitVec 64) :
    Preserves memOutside15 (PreSail.writeReg Register.EDWAR v : SailM PUnit) :=
  writeReg_bBitVec_64_out15 .EDWAR v (by decide)

theorem checkWP_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (f : FaultRecord) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (Out15Eq s₀) (AArch64_CheckWatchpoint f va acc sz) := by
  unfold AArch64_CheckWatchpoint
  ok_inv [occLabel_out15, writeReg_EDWAR_out15, numWatchpointsImpl_out15_okInv hb hw hc,
    wpMatch_out15_okInv hb hw hc,
    s1TransRegime1_out15, elUsingAArch32_out15, haltOnBPWP_out15, halt_out15]

theorem checkDebug_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) :
    OkInv (Out15Eq s₀) (AArch64_CheckDebug va acc sz) := by
  unfold AArch64_CheckDebug
  ok_inv [occLabel_out15, checkWP_out15_okInv hb hw hc, checkBP_out15_okInv hb hw hc,
    undefSecState_out15, noFault1_out15, currentSecState_out15, genDebugExcFrom_out15,
    genDebugExc_out15, haltOnBPWP_out15]



theorem translate_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (sz : Int) :
    OkInv (Out15Eq s₀) (AArch64_TranslateAddress va acc aligned sz) := by
  unfold AArch64_TranslateAddress
  ok_inv [occLabel_out15, fullTranslate_out15, gpc_out15, checkDebug_out15_okInv hb hw hc,
    transRegime_out15, getTSI_out15, startTrans_out15, endTrans_out15,
    speStart_out15, speStop_out15, haveRME_out15, impdefBool_out15]

theorem memSingleRead1_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned ispair : Bool) :
    OkInv (Out15Eq s₀) (AArch64_MemSingle_read__1 va sz acc aligned ispair) := by
  unfold AArch64_MemSingle_read__1
  ok_inv [occLabel_out15, translate_out15_okInv hb hw hc, abort_out15, a32Abort_out15,
    takeExc_out15,
    failTx_out15, accessIsTagChecked_out15, checkTag_out15, tagCheckFault_out15,
    memHasTx_out15, speSampleLS_out15, physMemRead_out15, handleExtReadAbort_out15,
    alignFault_out15, haveLSE2_out15, haveMTE2_out15, haveTME_out15,
    allInAlignedQty_out15, undefPMRS_out15, constrainBool_out15, impdefBool_out15]

theorem memSingleRead_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (aligned : Bool) :
    OkInv (Out15Eq s₀) (AArch64_MemSingle_read va sz acc aligned) := by
  unfold AArch64_MemSingle_read
  ok_inv [occLabel_out15, memSingleRead1_out15_okInv hb hw hc]

theorem memRead2_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair hi : Bool) :
    OkInv (Out15Eq s₀) (Mem_read__2 va sz acc ispair hi) := by
  unfold Mem_read__2
  ok_inv [occLabel_out15, memSingleRead1_out15_okInv hb hw hc, memSingleRead_out15_okInv hb hw hc,
    abort_out15, alignFault_out15, bigEndian_out15, unalignedFaults_out15,
    haveLSE2_out15, allInAlignedQty_out15, undefConstraint_out15]

theorem memRead_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) :
    OkInv (Out15Eq s₀) (Mem_read va sz acc) := by
  unfold Mem_read
  ok_inv [occLabel_out15, memRead2_out15_okInv hb hw hc]

theorem memReadP_out15_okInv {s₀ : State}
    (hb : s₀.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hw : s₀.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hc : s₀.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool) :
    OkInv (Out15Eq s₀) (Mem_read__1 va sz acc ispair) := by
  unfold Mem_read__1
  ok_inv [occLabel_out15, memRead2_out15_okInv hb hw hc]

omit hMF in
private theorem agree_of_out15 {s t : State} (hout : Out15Eq s t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs := by
  intro l' hl'
  simp only [List.mem_singleton] at hl'; subst hl'
  have hcopy : l'.copy t.regs default = l'.copy s.regs default := congrFun hout ⟨l', havoid⟩
  calc l'.copy s.regs t.regs
      = l'.copy (l'.copy s.regs default) t.regs :=
          (IsaWitness.Std.UserView.LocAlg.copy_src l' s.regs default _).symm
    _ = l'.copy (l'.copy t.regs default) t.regs := by rw [hcopy]
    _ = l'.copy t.regs t.regs := IsaWitness.Std.UserView.LocAlg.copy_src l' _ default _
    _ = t.regs := IsaWitness.Std.UserView.LocAlg.copy_self l' _

/-- OK-path register frame for  with the strict 19-location footprint
 (disjoint from , , , , , etc.). -/
theorem memRead_ok15_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (s t : State) (v : BitVec (sz * 8))
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_read va sz acc s = .ok v t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_out15 (memRead_out15_okInv hbp hwp hcb va sz acc s v t rfl hok) l havoid

/-- OK-path register frame for  with the strict 19-location footprint
 (disjoint from , , , , , etc.). -/
theorem memReadP_ok15_agree (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (s t : State) (v : BitVec (sz * 8))
    (hbp : s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1)
    (hwp : s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1)
    (hcb : s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1)
    (hok : Mem_read__1 va sz acc ispair s = .ok v t)
    (l : Loc) (havoid : ∀ x ∈ memReadOkWrites15, x.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  agree_of_out15 (memReadP_out15_okInv hbp hwp hcb va sz acc ispair s v t rfl hok) l havoid

end IsaWitness.Std.Mem.CallFootprintOk
