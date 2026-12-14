/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreReg
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.LoadStoreReg: FormData.Step for 9 LoadStore.Reg forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreReg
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

public theorem step_LdrReg : Forms.LoadStore.LdrReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrReg.D)
    (fun x : Forms.LoadStore.LdrReg.Fields => (⟨x.v, x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrReg.decode_eq

public theorem step_LdrbReg : Forms.LoadStore.LdrbReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrbReg.D)
    (fun x : Forms.LoadStore.LdrbReg.Fields => (⟨x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrbReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrbReg.decode_eq

public theorem step_LdrhReg : Forms.LoadStore.LdrhReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrhReg.D)
    (fun x : Forms.LoadStore.LdrhReg.Fields => (⟨x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrhReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrhReg.decode_eq

public theorem step_LdrsbReg : Forms.LoadStore.LdrsbReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrsbReg.D)
    (fun x : Forms.LoadStore.LdrsbReg.Fields => (⟨x.v, x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrsbReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrsbReg.decode_eq

public theorem step_LdrshReg : Forms.LoadStore.LdrshReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrshReg.D)
    (fun x : Forms.LoadStore.LdrshReg.Fields => (⟨x.v, x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrshReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrshReg.decode_eq

public theorem step_LdrswReg : Forms.LoadStore.LdrswReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrswReg.D)
    (fun x : Forms.LoadStore.LdrswReg.Fields => (⟨x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrswReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.LdrswReg.decode_eq

public theorem step_StrReg : Forms.LoadStore.StrReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrReg.D)
    (fun x : Forms.LoadStore.StrReg.Fields => (⟨x.v, x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrReg.decode_eq

public theorem step_StrbReg : Forms.LoadStore.StrbReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrbReg.D)
    (fun x : Forms.LoadStore.StrbReg.Fields => (⟨x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrbReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrbReg.decode_eq

public theorem step_StrhReg : Forms.LoadStore.StrhReg.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrhReg.D)
    (fun x : Forms.LoadStore.StrhReg.Fields => (⟨x.Rm, x.opt, x.S, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrhReg.Fields))
    (fun _ => rfl)
    (fun b x => by
      cases b <;> cases h1 : x.opt.getLsbD 1 <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg.StrhReg.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreReg
