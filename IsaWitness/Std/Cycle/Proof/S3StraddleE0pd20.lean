module
public import IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock
public import IsaWitness.Std.Cycle.Proof.S3StraddleAny

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR IsaWitness.Std.Cycle.Proof.S3StraddleVrBlock
open IsaWitness.Std.Cycle.Proof.S3StraddleAny

@[expose] public section

/-! # `e0pd` of the EL2&0 walk parameters, upper VA range (plan item 3.6) -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20
set_option autoImplicit false

#extract_vr_block IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20.el20VrBlock IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20.el20VrSuffix IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20.el20Prog from ArmFull.Functions.AArch64_S1TTWParamsEL20

set_option maxRecDepth 100000 in
/-- `el20Prog` is `AArch64_S1TTWParamsEL20` with its VA-range block named. -/
private theorem el20_eq : AArch64_S1TTWParamsEL20 = el20Prog := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The VA-range block of the EL2&0 walk parameters, upper range: `e0pd` is `TCR_EL2.E0PD1` under FEAT_E0PD. -/
private theorem vrBlockE0pd (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) (ss : SecurityState)
    (w1 : S1TTWParams) (c : Bool) (w2 : S1TTWParams) :
    OkR (el20VrBlock ss .VARange_UPPER w1 c w2) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1)) := by
  generalize hEdef : (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1) = E
  delta el20VrBlock
  try okr0_norm
  refine OkR.ite (fun h => absurd h (by decide)) (fun _ => ?_)
  okr0_tac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The EL2&0 walk-parameter code after the VA-range block keeps `e0pd`. -/
private theorem vrSufE0pd (ss : SecurityState) (vr : VARange) (w1 : S1TTWParams) (c : Bool)
    (w2 w : S1TTWParams) :
    OkRany (el20VrSuffix ss vr w1 c w2 w) (fun a => a.e0pd = w.e0pd) := by
  delta el20VrSuffix
  repeat' any_step
  all_goals assumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem el20_e0pd_upper' (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) :
    OkRval (AArch64_S1TTWParamsEL20 .SS_NonSecure .VARange_UPPER) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1)) := by
  generalize hEdef : (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1) = E
  rw [el20_eq]
  delta el20Prog
  repeat (first
    | exact OkRval.ofAny (OkRany.mono (vrSufE0pd _ _ _ _ _ _) (fun _ h => h.trans (by assumption)))
    | refine OkRval.bind (OkR.mono (vrBlockE0pd s0 b hE _ _ _ _) (fun _ h => h.trans hEdef)) (fun _ _ => ?_)
    | refine OkRval.bind (Q := fun _ => True)
        (by okr0_tac <;> first | exact tcr2El2_ok _ | exact undefS1TTW_ok _ _ | trivial) (fun _ _ => ?_))

/-- The EL2&0 walk parameters of the upper VA range: `e0pd` is `TCR_EL2.E0PD1` when FEAT_E0PD is implemented. -/
theorem el20_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) :
    OkRval (AArch64_S1TTWParamsEL20 .SS_NonSecure .VARange_UPPER) s0
      (fun a => a.e0pd = (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1)) :=
  el20_e0pd_upper' s0 b hE

end IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20
