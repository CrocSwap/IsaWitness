/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreLitPref
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.LoadStoreLitPref: FormData.Step for 7 Literal+Prefetch forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreLitPref
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit

private theorem eod_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {D1 : Bool → F1 → Prog} {D2 : Bool → F2 → Prog}
    {ks : List Nat} (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hD : ∀ b x, D2 b x = D1 b (to1 x))
    (hdec : EodDecodeEq f enc1 D1 ks) :
    ∀ (c : Case F2), c ∈ Forms.Impl.EodCases.cases D2 f.seeIndex ks →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]; dsimp only [Forms.Impl.EodCases.caseB]; rw [hD false x]
    exact hdec false real (to1 x) pc s ready hb
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]; dsimp only [Forms.Impl.EodCases.caseB]; rw [hD true x]
      exact hdec true real (to1 x) pc s ready hb
    · cases hc

private theorem bti_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {P1 : F1 → Prog} {P2 : Forms.Impl.BtiStep.ExecSpec F2}
    {ks : List Nat} (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hP : ∀ x, P2.prog x = P1 (to1 x))
    (hdec : EodDecodeEq f enc1 (fun b x => btiProg b (P1 x)) ks) :
    ∀ (c : Case F2), c ∈ Forms.Impl.BtiStep.cases P2 f.seeIndex ks →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]; dsimp only [Forms.Impl.BtiStep.caseOff]; rw [hP x]
    exact hdec false real (to1 x) pc s ready hb
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]; dsimp only [Forms.Impl.BtiStep.caseOn]; rw [hP x]
      exact hdec true real (to1 x) pc s ready hb
    · cases hc

public theorem step_LdrLit : Forms.LoadStore.LdrLit.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrLit.execSpec)
    (fun x : Forms.LoadStore.LdrLit.Fields => (⟨x.v, x.imm19, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.LdrLit.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.LdrLit.decode_eq_eod

public theorem step_LdrswLit : Forms.LoadStore.LdrswLit.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrswLit.execSpec)
    (fun x : Forms.LoadStore.LdrswLit.Fields => (⟨x.imm19, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.LdrswLit.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.LdrswLit.decode_eq_eod

public theorem step_PrfmLit : Forms.LoadStore.PrfmLit.data.Step :=
  bti_step (P2 := Forms.LoadStore.PrfmLit.execSpec)
    (fun x : Forms.LoadStore.PrfmLit.Fields => (⟨x.imm19, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmLit.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmLit.decode_eq_eod

public theorem step_PrfmImm : Forms.LoadStore.PrfmImm.data.Step :=
  eod_step (D2 := Forms.LoadStore.PrfmImm.D)
    (fun x : Forms.LoadStore.PrfmImm.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmImm.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmImm.decode_eq

public theorem step_PrfmReg : Forms.LoadStore.PrfmReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.PrfmReg.D)
    (fun x : Forms.LoadStore.PrfmReg.Fields =>
      (⟨x.Rm, x.optHi, x.optLo, x.S, x.Rn, x.rtHi, x.rtLo, x.allowed⟩
        : IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmReg.Fields))
    (fun _ => rfl)
    (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.PrfmReg.decode_eq

public theorem step_Prfum : Forms.LoadStore.Prfum.data.Step :=
  eod_step (D2 := Forms.LoadStore.Prfum.D)
    (fun x : Forms.LoadStore.Prfum.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.Prfum.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.Prfum.decode_eq

public theorem step_Rprfm : Forms.LoadStore.Rprfm.data.Step :=
  bti_step (P2 := Forms.LoadStore.Rprfm.execSpec)
    (fun x : Forms.LoadStore.Rprfm.Fields => (⟨x.Rm, x.optHi, x.optLo, x.S, x.Rn, x.rtLo⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.Rprfm.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref.Rprfm.decode_eq_eod

end IsaWitness.Release.FormsStep.LoadStoreLitPref
