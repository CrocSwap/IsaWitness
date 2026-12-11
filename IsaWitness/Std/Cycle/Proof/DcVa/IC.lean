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
public import IsaWitness.Std.Cycle.Proof.DcVa.DC
import all IsaWitness.Std.Cycle.Proof.DcVa.DC

/-! # `AArch64_IC__1` at PoU under the translation contract (`g_icPoU`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

set_option maxRecDepth 20000 in
theorem impdef_icNeeds : __IMPDEF_boolean "Instruction Cache needs translation" = (pure true : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

theorem g_icNeeds {Iw E : State → Prop} (o : CacheOpScope) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ICInstNeedsTranslation o) := by
  unfold ICInstNeedsTranslation; rw [impdef_icNeeds]; exact g_pure _ (fun _ h => h)

theorem g_assert_true {Iw E : State → Prop} (m : String) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.assert true m) := fun _ h => h

open Lean Elab Tactic Meta in
/-- The goal's program is `monadLift (CreateAccDescIC _) >>= _`. -/
elab "ic_head_accdesc" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let a := (p.getArg! 4).consumeMData
  let some x := a.getAppArgs.back? | throwError "no lift arg"
  unless x.getAppFn.consumeMData.isConstOf ``CreateAccDescIC do throwError "not CreateAccDescIC"

syntax "ic_one" : tactic
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ite; refine ge_ite _ ?_ ?_))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head Pure.pure; exact ge_pure _ (fun _ h => h)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head SailME.throw; exact ge_throwSME _ (fun _ h => h)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head Bind.bind; refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => h)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head MonadLiftT.monadLift; refine ge_monadLift ?_))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head MonadLift.monadLift; refine ge_monadLift ?_))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head liftM; refine ge_monadLift ?_))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ite; refine g_ite _ ?_ ?_))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head Pure.pure; exact g_pure _ (fun _ h => h)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ArmFull.occLabel; exact g_of_ps (ps_occLabel _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head undefined_SecurityState; exact g_of_ps (ps_undefSec _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head undefined_CacheRecord; exact g_of_ps (ps_undefCache _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ArmFull.readReg; exact g_of_ps (ps_readReg _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head IsInHost; exact g_isInHost))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head VMID_read; exact g_vmid))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ASID_read; exact g_asid))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ICInstNeedsTranslation; exact g_icNeeds _))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head CACHE_OP; exact g_of_ps (ps_cacheOp _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head __UNKNOWN_FullAddress; exact g_of_ps ps_unkFull))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head EL2Enabled; exact g_of_ps (ps_el2Enabled _ _)))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ev_head ArmFull.assert; exact g_assert_true _))
set_option hygiene false in
macro_rules | `(tactic| ic_one) => `(tactic| (ic_head_accdesc; refine ge_icTranslate_bind2 hFp ha64 hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_); rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩); simp only [hmd, Bool.false_eq_true, ↓reduceIte]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem g_icPoU (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hDc : DcTranslateContract W sX)
    (va : BitVec 64) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_IC__1 va CacheOpScope.CacheOpScope_PoU) := by
  unfold AArch64_IC__1
  refine g_runSME ?_
  simp (config := {decide := true}) only [Bool.false_eq_true, Bool.or_false, ↓reduceIte, Bool.not_true, Bool.not_false]
  repeat' ic_one

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
