/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.KitDcHelpP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcHelpP
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
public import IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
public import IsaWitness.Std.Cycle.Proof.DcVa.IcTranslateP
public import IsaWitness.Std.Cycle.Proof.DcVa.IC
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.DcVa.DC
import all IsaWitness.Std.Cycle.Proof.DcVa.IC
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # `AArch64_DC` at every by-VA scope in the census shape (`g_dcByVaP`, SysInstrErrors item 6) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}
set_option maxHeartbeats 2000000 in
theorem g_dcNeedsP (o : CacheOpScope) : GP W sX (DCInstNeedsTranslation o) := by
  unfold DCInstNeedsTranslation
  simp only [impdef_pocNoFault, impdef_pouNoFault]
  iterate 30 (all_goals (try sys_stepP))
  done

syntax "dc_oneP" : tactic
set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| dc_oneP) => `(tactic| first
  | (sys_bind_head CreateAccDescDC; refine g_dcTranslate_bind2P hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_); rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩); simp only [hmd, Bool.false_eq_true, ↓reduceIte])
  | (ev_head HaveSecureState; exact g_haveSecureStateP)
  | (ev_head __UNKNOWN_FullAddress; exact g_of_psP ps_unkFullP)
  | (ev_head __UNKNOWN_Shareability; exact g_of_psP ps_unkShareP)
  | (ev_head Bind.bind; refine g_bind_same ?_ (fun _ => ?_))
  | (ev_head EL2Enabled; exact g_of_psP ps_el2EnabledP)
  | (ev_head CACHE_OP; exact g_of_psP (ps_cacheOpP _))
  | (ev_head DCInstNeedsTranslation; exact g_dcNeedsP _)
  | (ev_head ASID_read; exact g_asidP)
  | (ev_head VMID_read; exact g_vmidP)
  | (ev_head IsInHost; exact g_isInHostP)
  | (ev_head ArmFull.readReg; exact g_of_psP (ps_readRegP _))
  | (ev_head undefined_CacheRecord; exact g_of_psP (ps_undefCacheP _))
  | (ev_head undefined_SecurityState; exact g_of_psP (ps_undefSecP _))
  | (ev_head ArmFull.occLabel; exact g_of_psP (ps_occLabelP _))
  | (ev_head Pure.pure; exact g_pure _ (fun _ h => h))
  | (ev_head ite; refine g_ite _ ?_ ?_)
  | sys_norm)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem g_dcByVaP (hDc : DcTranslateContractP W sX)
    (va : BitVec 64) (kind : CacheType) (op : CacheOp) (scope : CacheOpScope)
    (byVa : (scope == .CacheOpScope_SetWay) = false) (notPoE : (scope == .CacheOpScope_PoE) = false)
    (notPoPA : (scope == .CacheOpScope_PoPA) = false) (notInv : (op == .CacheOp_Invalidate) = false) :
    GP W sX (AArch64_DC va kind op scope) := by
  unfold AArch64_DC
  simp only [byVa, notPoE, notPoPA, notInv, impdef_poDP, impdef_poP, ite_self, pure_bind, Bool.false_eq_true, ↓reduceIte]
  repeat' dc_oneP

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
