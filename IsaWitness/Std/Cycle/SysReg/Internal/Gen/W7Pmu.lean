module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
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

/-! D316: the usual EL0 access mask leaves SW unconstrained. Combine the
separate start-state SW fact with EN and UEN at every PMUSERENR read. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem g_readSw {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (hC : GapCtx W sX)
    (hSW : _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get sX.regs) = 0#1)
    (hk : ∀ v, _get_PMUSERENR_EL0_Type_EN v = 0#1 → _get_PMUSERENR_EL0_Type_UEN v = 0#1 →
      _get_PMUSERENR_EL0_Type_SW v = 0#1 → G (ExecInvW W sX) Is Iw E (k v)) :
    G (ExecInvW W sX) Is Iw E (readReg Register.PMUSERENR_EL0 >>= k) := fun s hs => by
  obtain ⟨h0, _, _, h4, _⟩ := pmuserenr_bits_of_off (perfOffAt_of_gapCtx hC s hs)
  have hn : Loc.bBitVec_64 .PMUSERENR_EL0 ∉ W := by
    obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
    exact pmu_not_gapFp hws
  have he := execInvW_b64 hs .PMUSERENR_EL0 hn
  refine hk _ h0 h4 ?_ s hs
  show _get_PMUSERENR_EL0_Type_SW (s.regs.bank_BitVec_64 .PMUSERENR_EL0) = 0#1
  rw [he]
  exact hSW

public theorem okSw.ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hFp : WriteFpOK W) (_hd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hStart : ∀ inv s c acc, S3Hyp inv s c acc →
      _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get s.regs) = 0#1) :
    RootOK W sX _root_.ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a := by
  have hSW : _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get sX.regs) = 0#1 := by
    obtain ⟨_, s, _, _, _, _, _, H, hr⟩ := hC.reach
    show _get_PMUSERENR_EL0_Type_SW (sX.regs.bank_BitVec_64 .PMUSERENR_EL0) = 0#1
    rw [pmu_reachExec H.toS3HypBase hr]
    exact hStart _ _ _ _ H
  intro el op0 op1 crn op2 crm t _ht
  unfold GT _root_.ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  refine g_readPSTATE_bind (fun _ hi => el0_of_execInvW hi) (fun p hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.MDCR_EL3)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.HCR_EL2)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.SCR_EL3)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.HDFGWTR_EL2)) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg Register.MDCR_EL2)) (fun _ => ?_)
  refine g_ite_pos (by simp only [hp, EL0, beq_self_eq_true]) ?_
  cases hf : featureAt sX.regs .FEAT_PMUv3p9 <;> repeat' (first
    | ev_beta | sys_zeta | sys_norm
    | (sys_first_is Halted; refine g_halted_bind ?_)
    | (sys_first_is IsFeatureImplemented; refine g_bind_feature ?_; simp only [hf])
    | (sys_bind_head readReg; refine g_readSw hC hSW (fun _ hEN hUEN hBit => ?_))
    | sys_el2_bind
    | (sys_phead AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_systemAccessTrap hFp ha64 _ 24 (Or.inr (Or.inr rfl)) ?_)); solve | sys_trap_side)
    | (sys_phead ite; refine g_ite_pos ?_ ?_; sys_cond)
    | (sys_phead ite; refine g_ite_neg ?_ ?_; sys_cond)
    | (sys_phead ite; refine g_ite_h _ (fun hc => ?_) (fun hc => ?_)))

end IsaWitness.Std.Cycle.Proof.SysGen
