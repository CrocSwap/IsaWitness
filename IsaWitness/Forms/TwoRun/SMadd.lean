/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SExtract
public import IsaWitness.Forms.Multiply.Table0

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc Form FormData State UserReady Prog)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}

/-- MADD at either width. The multiplicands and accumulator can all be private,
including the zero-register accumulator used for MUL. -/
theorem smadd_decode_pair (hstep : Forms.Multiply.Madd.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Forms.Multiply.Madd.form.seeIndex s.regs })
    (real : Type) [SailReal real] (x : Forms.Multiply.Madd.Fields)
    (hsinvX : ∀ v s, sinv s → sinv { s with regs := Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (pc : Int) {s s' : State}
    (hu : UserReady Forms.Multiply.Madd.form s) (hu' : UserReady Forms.Multiply.Madd.form s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Multiply.Madd.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Multiply.Madd.data.encode x)) s s' := by
  refine sgprResult_decode_pair Forms.Multiply.Madd.data rfl hstep
    (Forms.Multiply.execSpec Forms.Multiply.Madd.op Forms.Multiply.Madd.operands) rfl
    hf hocc hsinvSee real x x.Rd ?_ hsinvX pc hu hu' hs
  exact .inr ⟨Forms.Multiply.drawSites (Forms.Multiply.Madd.op x),
    Forms.Multiply.result (Forms.Multiply.Madd.op x) (Forms.Multiply.Madd.operands x), rfl⟩

end IsaWitness.Forms.TwoRun
