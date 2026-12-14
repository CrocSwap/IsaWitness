/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreUnpriv
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # `Release.FormsStep.LoadStoreUnpriv`: `FormData.Step` for all 9 LoadStore.Unpriv forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreUnpriv
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnprivKit
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts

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

public theorem step_Ldtr : Forms.LoadStore.Ldtr.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtr.D)
    (fun x : Forms.LoadStore.Ldtr.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ : Ldtr.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtr.decode_eq

public theorem step_Ldtrb : Forms.LoadStore.Ldtrb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtrb.D)
    (fun x : Forms.LoadStore.Ldtrb.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ : Ldtrb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrb.decode_eq

public theorem step_Ldtrh : Forms.LoadStore.Ldtrh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtrh.D)
    (fun x : Forms.LoadStore.Ldtrh.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ : Ldtrh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrh.decode_eq

public theorem step_Ldtrsb : Forms.LoadStore.Ldtrsb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtrsb.D)
    (fun x : Forms.LoadStore.Ldtrsb.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ : Ldtrsb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsb.decode_eq

public theorem step_Ldtrsh : Forms.LoadStore.Ldtrsh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtrsh.D)
    (fun x : Forms.LoadStore.Ldtrsh.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ : Ldtrsh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsh.decode_eq

public theorem step_Ldtrsw : Forms.LoadStore.Ldtrsw.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldtrsw.D)
    (fun x : Forms.LoadStore.Ldtrsw.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ : Ldtrsw.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsw.decode_eq

public theorem step_Sttr : Forms.LoadStore.Sttr.data.Step :=
  eod_step (D2 := Forms.LoadStore.Sttr.D)
    (fun x : Forms.LoadStore.Sttr.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ : Sttr.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttr.decode_eq

public theorem step_Sttrb : Forms.LoadStore.Sttrb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Sttrb.D)
    (fun x : Forms.LoadStore.Sttrb.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ : Sttrb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrb.decode_eq

public theorem step_Sttrh : Forms.LoadStore.Sttrh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Sttrh.D)
    (fun x : Forms.LoadStore.Sttrh.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ : Sttrh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrh.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreUnpriv
