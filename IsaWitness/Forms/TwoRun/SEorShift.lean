/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SRegisterResult

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc Form FormData State UserReady Prog)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}

/-- EOR with a shifted register, including both widths and all shift modes. -/
theorem seorShift_decode_pair (hstep : Forms.LogicalShift.Eor.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.LogicalShift.Eor.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.LogicalShift.Eor.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.LogicalShift.Eor.form s) (hu' : UserReady Forms.LogicalShift.Eor.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Eor.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.LogicalShift.Eor.data.encode x)) s s' := by
  let a := Forms.LogicalShift.Eor.operands x
  let op := LogicalOp.LogicalOp_EOR
  refine sregisterResult_decode_pair Forms.LogicalShift.Eor.data rfl hstep
    (Forms.LogicalShift.execSpec op false false Forms.LogicalShift.Eor.operands)
    [3968, 3969] rfl hf hocc hsinvSee real x (xFp x.Rd)
    (Forms.LogicalShift.writeResult op false false a)
    (GprResult.frames x.Rd (fun r => (Forms.LogicalShift.result op false a r).1))
    (fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw)
    ?_ (fun s h => hsinvX _ s h) pc hu hu' hs
  change Forms.LogicalShift.execProg op false false a = _ ∨
    ∃ ks, Forms.LogicalShift.execProg op false false a = _
  unfold Forms.LogicalShift.execProg
  split
  · exact .inl rfl
  · exact .inr ⟨Forms.LogicalShift.sites, rfl⟩

end IsaWitness.Forms.TwoRun
