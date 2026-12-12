module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Esm
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.W7Trap
import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3

public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs

/-! The EL0 access check ends in a trap before the SVCR operation.
Keep the preamble explicit and apply the EC 29 rule at each exit. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem g_readESM {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (hC : GapCtx W sX)
    (h : ∀ v, _get_CPTR_EL3_Type_ESM v = 0#1 → G (ExecInvW W sX) Is Iw E (k v)) :
    G (ExecInvW W sX) Is Iw E (readReg Register.CPTR_EL3 >>= k) :=
  fun s hs => h _ (esm_off_of_gap hC hs) s hs

public theorem okSv.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4 {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hFp : WriteFpOK W) (_hd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : RootOK W sX _root_.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4 := by
  intro el op0 op1 crn op2 crm t _ht
  have hT : EL3SysTrapsAt W sX := by
    intro u e hI he
    cases e <;> try contradiction
    obtain ⟨rfl, hc⟩ := he
    exact el3SysTrap_of_gapCtx hC hFp ha64 hI _ hc
  unfold GT _root_.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4
  refine g_readPSTATE_bind (fun _ hi => el0_of_execInvW hi) (fun p hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  refine g_readESM hC (fun v hESM => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.CPACR_EL1)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.HCR_EL2)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.CPTR_EL2)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.HCR_EL2)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.CPTR_EL2)) (fun _ => ?_)
  refine g_ite_pos (by simp only [hp, EL0, beq_self_eq_true]) ?_
  simp only [hESM, beq_self_eq_true, Bool.and_true]
  cases hE : SimdAccess.el2At sX.regs <;> repeat' (first
    | ev_beta | sys_zeta | sys_norm
    | (sys_first_is Halted; refine g_halted_bind ?_)
    | (sys_first_is HaveEL; refine g_haveEL3_bind (fun _ h => haveEL3_of_execInvW h) ?_)
    | sys_el2_bind
    | (sys_bind_head readReg; refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_))
    | (sys_phead AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_smeSysTrap hC hFp ha64 _ ?_)); solve | sys_trap_side)
    | (sys_phead AArch64_SystemAccessTrap; exact g_of_pt (pt_of_ps (ps_el3SysTrap hT 29 (Or.inr (Or.inr rfl)))))
    | (sys_phead ite; refine g_ite_pos ?_ ?_; sys_cond)
    | (sys_phead ite; refine g_ite_neg ?_ ?_; sys_cond)
    | (sys_phead ite; refine g_ite_h _ (fun hc => ?_) (fun hc => ?_)))

end IsaWitness.Std.Cycle.Proof.SysGen
