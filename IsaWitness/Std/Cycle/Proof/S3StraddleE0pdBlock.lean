module
public import IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock
public import IsaWitness.Std.Cycle.Proof.S3StraddleAny

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock
open IsaWitness.Std.Cycle.Proof.S3StraddleAny

@[expose] public section

/-! # `e0pd` of the EL1&0 walk parameters: the VA-range block and the code after it (plan item 3.6) -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock
set_option autoImplicit false

#extract_vr_block IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock.el10VrBlock IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock.el10VrSuffix IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock.el10Prog from ArmFull.Functions.AArch64_S1TTWParamsEL10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The VA-range block of the EL1&0 walk parameters, upper range: `e0pd` is `TCR_EL1.E0PD1` under FEAT_E0PD. -/
theorem vrBlockE0pd (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b)
    (w1 : S1TTWParams) (c : Bool) (w2 : S1TTWParams) :
    OkR (el10VrBlock .VARange_UPPER w1 c w2) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1)) := by
  generalize hEdef : (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1) = E
  delta el10VrBlock
  try okr0_norm
  first
  | (refine OkR.ite (fun h => absurd h (by decide)) (fun _ => ?_); okr0_tac)
  | okr0_tac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The EL1&0 walk-parameter code after the VA-range block keeps `e0pd`. -/
theorem vrSufE0pd (vr : VARange) (w1 : S1TTWParams) (c : Bool) (w2 w : S1TTWParams) :
    OkRany (el10VrSuffix vr w1 c w2 w) (fun a => a.e0pd = w.e0pd) := by
  delta el10VrSuffix
  repeat' any_step
  all_goals first
    | assumption
    | (split <;> first | assumption | (split <;> assumption))
    | (split <;> simp_all)

end IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock
