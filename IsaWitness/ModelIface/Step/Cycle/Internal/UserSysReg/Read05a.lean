/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read05a
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.CCSIDR_EL1_SysRegRead_5f1582fb2f446af0
#sysreg_proj_gt ArmFull.Functions.CLIDR_EL1_SysRegRead_e5c2643fd321419d
section
open IsaWitness.ModelIface.Step.S3DcVa

private theorem ps_dbgdtr_read1 {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State} :
    Ps W sX (DBGDTR_EL0_read__1 ()) := by
  unfold DBGDTR_EL0_read__1
  refine ps_bind (ps_readReg _) fun _ =>
    ps_bind ?_ fun _ =>
      ps_bind (ps_ite _ (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _)
        (fun _ => ps_bind ?_ fun _ =>
          ps_ite _ (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _)
            (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _))) fun _ =>
        ps_bind ?_ fun _ =>
          ps_ite _ (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _)
            (fun _ => ps_bind ?_ fun _ =>
              ps_ite _ (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _)
                (fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _))
  all_goals
    unfold __IMPDEF_boolean ImpDefBool
    simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
    first | exact ps_readReg _ | exact ps_pure _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem DBGDTR_EL0_SysRegRead_59f5860954a90673_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.DBGDTR_EL0_SysRegRead_59f5860954a90673
        el op0 op1 crn op2 crm t) := by
  unfold DBGDTR_EL0_SysRegRead_59f5860954a90673
  refine g_bind_readPSTATE _ fun p hp =>
    g_bind_ps (ps_readReg _) fun _ =>
      g_bind_ps (ps_readReg _) fun _ =>
        g_bind_ps (ps_readReg _) fun _ =>
          g_bind_ps (ps_readReg _) fun _ =>
            g_bind_halted _ ?_
  refine g_ite_neg (by decide) ?_
  refine g_ite_pos (by simp [hp, EL0]) ?_
  refine g_iteH (fun _ => ?_) (fun _ => ?_)
  · sysreg_proj_gt
  refine g_bind_psEL2 (psEL2_bind_el2 psEL2_el2Enabled fun _ h =>
    psEL2_pure_of fun h' => h (Bool.and_eq_true _ _ |>.mp h').1) fun _ h11 =>
    g_iteH (fun h => g_trap2 ctx (h11 h) _ (by decide)) (fun _ => ?_)
  refine g_bind_psEL2 (psEL2_bind_el2 psEL2_el2Enabled fun _ h =>
    psEL2_ite _ (fun h' => psEL2_of_el2
      (ps_bind (ps_readReg _) fun _ => ps_bind (ps_pure _) fun _ =>
        ps_ite _ (fun _ => ps_pure _) (fun _ => ps_bind (ps_readReg _) fun _ =>
          ps_bind (ps_readReg _) fun _ => ps_pure _)) (h h'))
      (fun _ => psEL2_pure_false)) fun _ h17 =>
    g_iteH (fun h => g_trap2 ctx (h17 h) _ (by decide)) (fun _ => ?_)
  refine g_bind_ps (ps_bind (ps_haveEL _) fun _ => ps_pure _) fun _ =>
    g_iteH (fun _ => g_trap3 ctx _ (by decide)) (fun _ => ?_)
  refine g_bind_ps (ps_bind (ps_haveEL _) fun _ => ps_pure _) fun _ =>
    g_iteH (fun _ => g_trap3 ctx _ (by decide)) (fun _ => ?_)
  exact g_bind_ps ps_dbgdtr_read1 fun _ => g_xSet64 _ ht _

end

#sysreg_proj_gt ArmFull.Functions.DIT_SysRegRead_80b5d608e76aa495
#sysreg_proj_gt ArmFull.Functions.ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603
#sysreg_proj_gt ArmFull.Functions.ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943
#sysreg_proj_gt ArmFull.Functions.ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122
#sysreg_proj_gt ArmFull.Functions.ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5

end IsaWitness.ModelIface.Step.SysReg.Projected.Read05a
