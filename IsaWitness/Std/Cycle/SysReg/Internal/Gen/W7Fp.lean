/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import IsaWitness.Std.Cycle.Proof.S3El3RouteDischarge
import IsaWitness.Std.Cycle.Proof.S3UserSysFp
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import IsaWitness.Std.Kit.SysTableFpGate
import IsaWitness.Std.Arch.SysTableFp

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.SysTable
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! These handlers inline their trap check. Use the exact EL0 gate summary
and derive its EL3 branch from the dispatcher's existing footprint.
The handler bodies ignore the instruction selectors and use only t. -/

private theorem index5 (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) : ∃ i : BitVec 5, t = (i.toNat : Int) := by
  have hn : t.toNat < 2^5 := by omega
  exact ⟨BitVec.ofNat 5 t.toNat, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega⟩

public theorem okT.ArmFull.Functions.FPCR_SysRegRead_48b824e8174adfc0 {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hW : WriteFpOK W) (hD : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : RootOK W sX _root_.ArmFull.Functions.FPCR_SysRegRead_48b824e8174adfc0 := by
  intro el op0 op1 crn op2 crm t ht
  obtain ⟨i, rfl⟩ := index5 t ht
  have hT : EL3TrapsAt W sX := fun _ e hI h => el3Traps_of_gapFp e hC.foot hW hD ha64 hI h
  refine g_of_pt (pt_iff.2 fun u hI => ?_)
  have hel : u.regs.PSTATE.EL = EL0 := el0_of_execInvW hI
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (_root_.ArmFull.Functions.FPCR_SysRegRead_48b824e8174adfc0 el 3#2 3#3 4#4 0#3 4#4 i.toNat u)
  rw [fpcrRead_gate el i u hel]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ (fpEl3Trap_of_el3TrapsAt hT)) u hI
  exact pt_bind_ps_pt (ps_readReg Register.FPCR) fun v =>
    pt_bind_ps_pt (ps_iff.2 fun s hs => by rw [fpcr_get]; exact hs) fun w => pt_x_set64 W sX i w

public theorem okT.ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0 {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hW : WriteFpOK W) (hD : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : RootOK W sX _root_.ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0 := by
  intro el op0 op1 crn op2 crm t ht
  obtain ⟨i, rfl⟩ := index5 t ht
  have hT : EL3TrapsAt W sX := fun _ e hI h => el3Traps_of_gapFp e hC.foot hW hD ha64 hI h
  refine g_of_pt (pt_iff.2 fun u hI => ?_)
  have hel : u.regs.PSTATE.EL = EL0 := el0_of_execInvW hI
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (_root_.ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0 el 3#2 3#3 4#4 1#3 4#4 i.toNat u)
  rw [fpsrRead_gate el i u hel]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ (fpEl3Trap_of_el3TrapsAt hT)) u hI
  exact pt_bind_ps_pt (ps_readReg Register.FPSR) fun v => pt_x_set64 W sX i _

public theorem okT.ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4 {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hW : WriteFpOK W) (hD : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : RootOK W sX _root_.ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4 := by
  intro el op0 op1 crn op2 crm t ht
  obtain ⟨i, rfl⟩ := index5 t ht
  have hT : EL3TrapsAt W sX := fun _ e hI h => el3Traps_of_gapFp e hC.foot hW hD ha64 hI h
  refine g_of_pt (pt_iff.2 fun u hI => ?_)
  have hel : u.regs.PSTATE.EL = EL0 := el0_of_execInvW hI
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (_root_.ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4 el 3#2 3#3 4#4 0#3 4#4 i.toNat u)
  rw [fpcrWrite_gate el i u hel]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ (fpEl3Trap_of_el3TrapsAt hT)) u hI
  exact pt_bind_ps_pt (ps_x_read64 W sX i) fun v => pt_iff.2 fun w hw => by
    rw [fpcr_set]
    exact execW_of_frames (.field .FPCR) (fpcrPut (Mk_FPCR_Type v)) (fpcrWriteRow.put_frames _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hw.1.1

public theorem okT.ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d {W : Footprint} {sX : State}
    (hC : GapCtx W sX) (hW : WriteFpOK W) (hD : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : RootOK W sX _root_.ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d := by
  intro el op0 op1 crn op2 crm t ht
  obtain ⟨i, rfl⟩ := index5 t ht
  have hT : EL3TrapsAt W sX := fun _ e hI h => el3Traps_of_gapFp e hC.foot hW hD ha64 hI h
  refine g_of_pt (pt_iff.2 fun u hI => ?_)
  have hel : u.regs.PSTATE.EL = EL0 := el0_of_execInvW hI
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (_root_.ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d el 3#2 3#3 4#4 1#3 4#4 i.toNat u)
  rw [fpsrWrite_gate el i u hel]
  refine pt_iff.1 (pt_fpGateRaw hW ha64 ?_ (fpEl3Trap_of_el3TrapsAt hT)) u hI
  exact pt_bind_ps_pt (ps_x_read64 W sX i) fun v => pt_iff.2 fun w hw => by
    simp only [PreSail.writeReg_apply]
    exact execW_of_frames (.field .FPSR) (fpsrPut (Mk_FPSR_Type v)) (fpsrWriteRow.put_frames _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hw.1.1

end IsaWitness.Std.Cycle.Proof.SysGen
