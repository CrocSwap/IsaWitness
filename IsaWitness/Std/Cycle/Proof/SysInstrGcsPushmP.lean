/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SysInstrPBase
public import IsaWitness.Std.Cycle.Proof.SysTrapPC
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-! # GCSPUSHM at EL0 in the error-census form (burn-5, D407)

`SysOpsW.opsWe.gcspushm` at `GP`: the PUSHMEn traps (EL1, or EL2) give `TakenRegs` via `sysTrapPC_takenRegs`;
otherwise GCS is off (`SCR_EL3.GCSEn = 0`) and the instruction ends at EL0. Nothing is written before either end. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysOpsU
open IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- **GCSPUSHM at EL0, census form.** -/
theorem gp_gcspushm (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    GP W sX (GCSPUSHM_SysOpsWrite_7d31b427953fb1be el op0 op1 crn op2 crm t) := fun s hsP => by
  have hs := hsP.1
  have hel := el0_beq (el0_of_strong hs)
  have h3 : featureAt s.regs .FEAT_AA32EL3 = false := (userCtx_of_strong hs.1.1).noAArch32Above.2.2
  unfold GCSPUSHM_SysOpsWrite_7d31b427953fb1be
  repeat (refine runOK2_bind_ok' rfl ?_)
  refine runOK2_ite_pos hel ?_
  have f1 := el2Enabled_frame (userCtx_of_strong hs.1.1)
  have hs1 : ExecInvP W sX (el2Enabled s).2 := execInvP_same (el2Enabled_regs s) f1.1 f1.2 hsP
  refine runOK2_bind_ok' ((bind_ok' (el2Enabled_run s)).trans rfl) ?_
  split
  · exact sysTrapPC_takenRegs hs1.1.1.1 (projRegs_of_execInvP hs1) (Or.inl rfl) (Or.inr (Or.inr rfl))
  · have f2 := el2Enabled_frame (userCtx_of_strong hs1.1.1.1)
    have hs2 : ExecInvP W sX (el2Enabled (el2Enabled s).2).2 :=
      execInvP_same (el2Enabled_regs _) f2.1 f2.2 hs1
    have hb : (el2Enabled (el2Enabled s).2).1 = (el2Enabled s).1 :=
      Exception.el2Enabled_congr s _ (el2Enabled_regs s) h3
    refine runOK2_bind_ok' ((bind_ok' (el2Enabled_run _)).trans rfl) ?_
    split
    · rename_i hc
      have hen : (el2Enabled (el2Enabled (el2Enabled s).2).2).1 = true := by
        rw [Exception.el2Enabled_congr s _ ((el2Enabled_regs _).trans (el2Enabled_regs s)) h3, ← hb]
        simp only [Bool.and_eq_true] at hc; exact hc.1.1
      exact sysTrapPC_takenRegs hs2.1.1.1 (projRegs_of_execInvP hs2) (Or.inr ⟨rfl, hen⟩) (Or.inr (Or.inr rfl))
    · obtain ⟨v, hv⟩ := x_read_ok t ht (el2Enabled (el2Enabled s).2).2
      refine runOK2_bind_ok' hv ?_
      unfold ArmFull.Functions.GCSPUSHM
      have hel2 : (Register.PSTATE.get (el2Enabled (el2Enabled s).2).2.regs).EL = EL0 := el0_of_strong hs2.1
      refine runOK2_bind_ok' rfl ?_
      refine runOK2_bind_ok' (by rw [hel2]; exact gcsEnabled_el0_at hs2.1 hg) ?_
      refine runOK2_ite_pos (by decide) ?_
      rw [bind_err (x := EndOfInstruction ()) rfl]
      exact gp_eoi hel2

end

end IsaWitness.Std.Cycle.Proof.SysOpsU
