module
public import IsaWitness.Std.Cycle.Proof.S3StraddleOkR

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR

@[expose] public section

/-! # `e0pd` of the EL1&0 walk parameters, upper VA range (plan item 3.6) -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleE0pd
set_option autoImplicit false

theorem e0pd_eval (s0 : State) :
    EvalTo (HaveE0PDExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_E0PD)]!) := by
  unfold HaveE0PDExt IsFeatureImplemented; eval_tac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem el10_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) :
    OkR (AArch64_S1TTWParamsEL10 .VARange_UPPER) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1)) := by
  generalize hEdef : (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1) = E
  unfold AArch64_S1TTWParamsEL10
  okr0_tac

end IsaWitness.Std.Cycle.Proof.S3StraddleE0pd
