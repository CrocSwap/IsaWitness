module
public import IsaWitness.Std.Cycle.Proof.S3StraddleE0pd
public import IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR IsaWitness.Std.Cycle.Proof.S3StraddleAny
open IsaWitness.Std.Cycle.Proof.S3StraddleE0pd IsaWitness.Std.Cycle.Proof.S3StraddleE0pd20

@[expose] public section

/-! # `e0pd` of the walk parameters of an upper-range address (plan item 3.6)

For an address with bit 55 set, the stage-1 walk parameters of the EL1&0 and EL2&0 regimes carry `E0PD1` of the
regime's TCR when FEAT_E0PD is implemented. -/

namespace IsaWitness.Std.Cycle.Proof.S3StraddleGetWp
set_option autoImplicit false

theorem getVARange_upper (va : BitVec 64) (h : va.getLsbD 55 = true) :
    AArch64_GetVARange va = .VARange_UPPER := by
  have ha : Sail.BitVec.access va 55 = 1#1 := by
    unfold Sail.BitVec.access
    have : va[55]! = true := by
      first
        | (simp only [BitVec.getElem!_eq_getLsbD, h]; done)
        | (rw [getElem!_pos va 55 (by decide)]; simpa [BitVec.getElem_eq_getLsbD] using h)
        | simpa using h
    rw [this]; rfl
  unfold AArch64_GetVARange
  rw [ha, ite_eq_right (by decide)]

/-- The walk parameters of an upper-range address keep `E0PD1` of the regime's TCR. -/
def tcrE0pd1 (regime : Regime) (s0 : State) : BitVec 1 :=
  match regime with
  | .Regime_EL20 => _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs)
  | _ => _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s0.regs)

set_option maxRecDepth 100000 in
theorem getS1_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) (regime : Regime)
    (hreg : regime = .Regime_EL20 ∨ regime = .Regime_EL10) (va : BitVec 64) (h55 : va.getLsbD 55 = true) :
    OkRval (AArch64_GetS1TTWParams regime .SS_NonSecure va) s0
      (fun a => a.e0pd = if b then tcrE0pd1 regime s0 else 0#1) := by
  have hv := getVARange_upper va h55
  unfold AArch64_GetS1TTWParams
  refine OkRval.bind (Q := fun _ => True) (by okr0_tac <;> first | exact undefS1TTW_ok _ _ | trivial)
    (fun _ _ => ?_)
  rcases hreg with rfl | rfl
  · show OkRval (AArch64_S1TTWParamsEL20 .SS_NonSecure (AArch64_GetVARange va)) s0 _
    rw [hv]
    exact el20_e0pd_upper s0 b hE
  · show OkRval (AArch64_S1TTWParamsEL10 (AArch64_GetVARange va)) s0 _
    rw [hv]
    exact OkRval.ofOkR (el10_e0pd_upper s0 b hE)

/-- The same, read off a successful run (`CfgFacts.wpRun`). -/
theorem wp_e0pd_upper {s : State} {regime : Regime} {va : BitVec 64} {wp : S1TTWParams}
    (hw : runVal (AArch64_GetS1TTWParams regime .SS_NonSecure va) s = some wp)
    (hreg : regime = .Regime_EL20 ∨ regime = .Regime_EL10) (h55 : va.getLsbD 55 = true) :
    wp.e0pd = if (Register.FeatureImpl.get s.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_E0PD)]!
      then tcrE0pd1 regime s else 0#1 :=
  (getS1_e0pd_upper s _ (e0pd_eval s) regime hreg va h55).runVal hw rfl

end IsaWitness.Std.Cycle.Proof.S3StraddleGetWp

/-! Satisfiability: the hypotheses hold together (a concrete upper-range address). -/
example : (0x0080000000000000#64 : BitVec 64).getLsbD 55 = true := by decide
