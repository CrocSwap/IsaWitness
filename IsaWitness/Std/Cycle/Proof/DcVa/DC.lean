module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
public import IsaWitness.Std.Cycle.Proof.DcVa.Translate
import all IsaWitness.Std.Cycle.Proof.DcVa.Translate
public import IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops

/-! # `AArch64_DC` at every by-VA scope under the translation contract (`g_dcByVa`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ps_unkShare : Ps W sX (__UNKNOWN_Shareability ()) := ps_of_same (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
theorem ps_unkFull : Ps W sX (__UNKNOWN_FullAddress ()) := ps_of_same (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)

set_option maxHeartbeats 2000000 in
theorem g_haveSecureState : G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (HaveSecureState ()) := by
  unfold HaveSecureState; sys_steps

syntax "dc_one" : tactic
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| sys_norm)
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head ite; refine g_ite _ ?_ ?_))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head Pure.pure; exact g_pure _ (fun _ h => h)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head ArmFull.occLabel; exact g_of_ps (ps_occLabel _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head undefined_SecurityState; exact g_of_ps (ps_undefSec _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head undefined_CacheRecord; exact g_of_ps (ps_undefCache _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head ArmFull.readReg; exact g_of_ps (ps_readReg _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head IsInHost; exact g_isInHost))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head VMID_read; exact g_vmid))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head ASID_read; exact g_asid))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head DCInstNeedsTranslation; exact g_dcNeeds _))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head CACHE_OP; exact g_of_ps (ps_cacheOp _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head EL2Enabled; exact g_of_ps (ps_el2Enabled _ _)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head Bind.bind; refine g_bind_same ?_ (fun _ => ?_)))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head __UNKNOWN_Shareability; exact g_of_ps ps_unkShare))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head __UNKNOWN_FullAddress; exact g_of_ps ps_unkFull))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (ev_head HaveSecureState; exact g_haveSecureState))
set_option hygiene false in
macro_rules | `(tactic| dc_one) => `(tactic| (sys_bind_head CreateAccDescDC; refine g_dcTranslate_bind2 hFp ha64 hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_); rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩); simp only [hmd, Bool.false_eq_true, ↓reduceIte]))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem g_dcByVa (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hDc : DcTranslateContract W sX)
    (va : BitVec 64) (kind : CacheType) (op : CacheOp) (scope : CacheOpScope)
    (byVa : (scope == .CacheOpScope_SetWay) = false) (notPoE : (scope == .CacheOpScope_PoE) = false)
    (notPoPA : (scope == .CacheOpScope_PoPA) = false) (notInv : (op == .CacheOp_Invalidate) = false) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_DC va kind op scope) := by
  unfold AArch64_DC
  simp only [byVa, notPoE, notPoPA, notInv, impdef_poDP, impdef_poP, ite_self, pure_bind, Bool.false_eq_true, ↓reduceIte]
  repeat' dc_one

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
