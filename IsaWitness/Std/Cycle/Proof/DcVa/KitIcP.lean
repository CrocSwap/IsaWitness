/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.KitDcP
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
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcP

/-! # `AArch64_IC__1` at PoU in the census shape (`g_icPoUP`, SysInstrErrors item 6) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}
syntax "ic_oneP" : tactic
set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| ic_oneP) => `(tactic| first
  | (ic_head_accdesc; refine ge_icTranslate_bind2P hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_); rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩); simp only [hmd, Bool.false_eq_true, ↓reduceIte])
  | (ev_head ArmFull.assert; exact g_assert_trueP _)
  | (ev_head EL2Enabled; exact g_of_psP ps_el2EnabledP)
  | (ev_head __UNKNOWN_FullAddress; exact g_of_psP ps_unkFullP)
  | (ev_head CACHE_OP; exact g_of_psP (ps_cacheOpP _))
  | (ev_head ICInstNeedsTranslation; exact g_icNeedsP _)
  | (ev_head ASID_read; exact g_asidP)
  | (ev_head VMID_read; exact g_vmidP)
  | (ev_head IsInHost; exact g_isInHostP)
  | (ev_head ArmFull.readReg; exact g_of_psP (ps_readRegP _))
  | (ev_head undefined_CacheRecord; exact g_of_psP (ps_undefCacheP _))
  | (ev_head undefined_SecurityState; exact g_of_psP (ps_undefSecP _))
  | (ev_head ArmFull.occLabel; exact g_of_psP (ps_occLabelP _))
  | (ev_head Pure.pure; exact g_pure _ (fun _ h => h))
  | (ev_head ite; refine g_ite _ ?_ ?_)
  | (ev_head liftM; refine ge_monadLift ?_)
  | (ev_head MonadLift.monadLift; refine ge_monadLift ?_)
  | (ev_head MonadLiftT.monadLift; refine ge_monadLift ?_)
  | (ev_head Bind.bind; refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => h))
  | (ev_head SailME.throw; exact ge_throwSME _ (fun _ h => h))
  | (ev_head Pure.pure; exact ge_pure _ (fun _ h => h))
  | (ev_head ite; refine ge_ite _ ?_ ?_))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem g_icPoUP (hDc : DcTranslateContractP W sX) (va : BitVec 64) :
    GP W sX (AArch64_IC__1 va CacheOpScope.CacheOpScope_PoU) := by
  unfold AArch64_IC__1
  refine g_runSME ?_
  simp (config := {decide := true}) only [Bool.false_eq_true, Bool.or_false, ↓reduceIte, Bool.not_true, Bool.not_false]
  repeat' ic_oneP

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
