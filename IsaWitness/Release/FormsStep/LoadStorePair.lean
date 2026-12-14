/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStorePair
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStorePair: FormData.Step for 11 Pair forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStorePair
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit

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

public theorem step_Ldnp : Forms.LoadStore.Ldnp.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldnp.D)
    (fun x : Forms.LoadStore.Ldnp.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.Ldnp.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.Ldnp.decode_eq

public theorem step_LdpOffset : Forms.LoadStore.LdpOffset.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpOffset.D)
    (fun x : Forms.LoadStore.LdpOffset.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpOffset.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpOffset.decode_eq

public theorem step_LdpPost : Forms.LoadStore.LdpPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpPost.D)
    (fun x : Forms.LoadStore.LdpPost.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpPost.decode_eq

public theorem step_LdpPre : Forms.LoadStore.LdpPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpPre.D)
    (fun x : Forms.LoadStore.LdpPre.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpPre.decode_eq

public theorem step_LdpswOffset : Forms.LoadStore.LdpswOffset.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpswOffset.D)
    (fun x : Forms.LoadStore.LdpswOffset.Fields => (⟨x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpswOffset.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpswOffset.decode_eq

public theorem step_LdpswPost : Forms.LoadStore.LdpswPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpswPost.D)
    (fun x : Forms.LoadStore.LdpswPost.Fields => (⟨x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpswPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairA.LdpswPost.decode_eq

public theorem step_LdpswPre : Forms.LoadStore.LdpswPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdpswPre.D)
    (fun x : Forms.LoadStore.LdpswPre.Fields => (⟨x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.LdpswPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.LdpswPre.decode_eq

public theorem step_Stnp : Forms.LoadStore.Stnp.data.Step :=
  eod_step (D2 := Forms.LoadStore.Stnp.D)
    (fun x : Forms.LoadStore.Stnp.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.Stnp.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.Stnp.decode_eq

public theorem step_StpOffset : Forms.LoadStore.StpOffset.data.Step :=
  eod_step (D2 := Forms.LoadStore.StpOffset.D)
    (fun x : Forms.LoadStore.StpOffset.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpOffset.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpOffset.decode_eq

public theorem step_StpPost : Forms.LoadStore.StpPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.StpPost.D)
    (fun x : Forms.LoadStore.StpPost.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpPost.decode_eq

public theorem step_StpPre : Forms.LoadStore.StpPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.StpPre.D)
    (fun x : Forms.LoadStore.StpPre.Fields => (⟨x.sf, x.imm7, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairB.StpPre.decode_eq

end IsaWitness.Release.FormsStep.LoadStorePair
