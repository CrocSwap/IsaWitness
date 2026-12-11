module
public import IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock
import all IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR IsaWitness.Std.Cycle.Proof.S3StraddleAny
open IsaWitness.Std.Cycle.Proof.S3StraddleE0pdBlock

@[expose] public section

/-! # `e0pd` of the EL1&0 walk parameters, upper VA range (plan item 3.6)

The proof is split at the VA-range block (`S3StraddleE0pdBlock`): the block sets `e0pd`, and the code after it
keeps it. -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleE0pd
set_option autoImplicit false

theorem e0pd_eval (s0 : State) :
    EvalTo (HaveE0PDExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_E0PD)]!) := by
  unfold HaveE0PDExt IsFeatureImplemented; eval_tac

set_option maxRecDepth 100000 in
/-- `el10Prog` is `AArch64_S1TTWParamsEL10` with its VA-range block named. -/
private theorem el10_eq : AArch64_S1TTWParamsEL10 = el10Prog := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The EL1&0 walk parameters of the upper VA range: `e0pd` is `TCR_EL1.E0PD1` when FEAT_E0PD is implemented. -/
theorem el10_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) :
    OkRval (AArch64_S1TTWParamsEL10 .VARange_UPPER) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1)) := by
  generalize hEdef : (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1) = E
  rw [el10_eq]
  delta el10Prog
  repeat (first
    | exact OkRval.ofAny (OkRany.mono (vrSufE0pd _ _ _ _ _) (fun _ h => h.trans (by assumption)))
    | refine OkRval.bind (OkR.mono (vrBlockE0pd s0 b hE _ _ _) (fun _ h => h.trans hEdef)) (fun _ _ => ?_)
    | refine OkRval.bind (Q := fun _ => True)
        (by okr0_tac <;> first | exact tcr2El1_ok _ | exact undefS1TTW_ok _ _ | trivial) (fun _ _ => ?_))

/-- Satisfiability: the premise `hE` of `el10_e0pd_upper` and `S3StraddleE0pdBlock.vrBlockE0pd` holds in every
state, so the two lemmas apply everywhere. -/
theorem el10_e0pd_upper_sat (s0 : State) : ∃ b, EvalTo (HaveE0PDExt ()) s0 b ∧
    OkRval (AArch64_S1TTWParamsEL10 .VARange_UPPER) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs) else 0#1)) :=
  ⟨_, e0pd_eval s0, el10_e0pd_upper s0 _ (e0pd_eval s0)⟩

end IsaWitness.Std.Cycle.Proof.S3StraddleE0pd
