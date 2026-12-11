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

/-! # Step lemmas for the cache-maintenance bodies: UNKNOWN draws, CACHE_OP, IsInHost, VMID/ASID, IMPDEF choices -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ps_undefSec (l : ChoiceLabel) : Ps W sX (undefined_SecurityState l ()) :=
  ps_of_same (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
open IsaWitness.Std.Cycle in
theorem ps_undefCache (l : ChoiceLabel) : Ps W sX (undefined_CacheRecord l ()) :=
  ps_of_same (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
open IsaWitness.Std.Cycle in
theorem ps_cacheOp (c : CacheRecord) : Ps W sX (CACHE_OP c) :=
  ps_of_same (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)

set_option maxHeartbeats 2000000 in
theorem g_isInHost : G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (IsInHost ()) := by
  unfold IsInHost; sys_steps
private theorem g_of_dq {Iw E : State → Prop} {α : Type} {m : SailM α} (h : DQ W sX m) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E m := fun s hs => by
  obtain ⟨v, t, hr, hf⟩ := h s hs
  rw [hr]; exact execInvW_frame hf hs
theorem g_vmid {Iw E : State → Prop} : G (ExecInvW W sX) (ExecInvW W sX) Iw E (VMID_read ()) :=
  g_of_dq dq_vmid
theorem g_asid {Iw E : State → Prop} : G (ExecInvW W sX) (ExecInvW W sX) Iw E (ASID_read ()) :=
  g_of_dq dq_asid

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head undefined_SecurityState; exact g_of_ps (ps_undefSec _)))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head undefined_CacheRecord; exact g_of_ps (ps_undefCache _)))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head CACHE_OP; exact g_of_ps (ps_cacheOp _)))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head IsInHost; exact g_isInHost))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head VMID_read; exact g_vmid))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head ASID_read; exact g_asid))

set_option maxRecDepth 20000 in
theorem impdef_pocNoFault : __IMPDEF_boolean "No fault generated for DC operations if PoC is before any level of cache" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl
set_option maxRecDepth 20000 in
theorem impdef_pouNoFault : __IMPDEF_boolean "No fault generated for DC operations if PoU is before any level of cache" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl
set_option maxRecDepth 20000 in
theorem impdef_poDP : __IMPDEF_boolean "Memory system does not supports PoDP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl
set_option maxRecDepth 20000 in
theorem impdef_poP : __IMPDEF_boolean "Memory system does not supports PoP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

set_option maxHeartbeats 2000000 in
theorem g_dcNeeds (o : CacheOpScope) : G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (DCInstNeedsTranslation o) := by
  unfold DCInstNeedsTranslation
  simp only [impdef_pocNoFault, impdef_pouNoFault]
  iterate 30 (all_goals (try sys_step))
  done

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
