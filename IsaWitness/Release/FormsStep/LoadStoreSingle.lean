/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreSingle
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.LoadStoreSingle: FormData.Step for 36 LoadStore single-reg forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreSingle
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

public theorem step_Ldur : Forms.LoadStore.Ldur.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldur.D)
    (fun x : Forms.LoadStore.Ldur.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldur.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldur.decode_eq

public theorem step_Ldurb : Forms.LoadStore.Ldurb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldurb.D)
    (fun x : Forms.LoadStore.Ldurb.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldurb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldurb.decode_eq

public theorem step_Ldurh : Forms.LoadStore.Ldurh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldurh.D)
    (fun x : Forms.LoadStore.Ldurh.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldurh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldurh.decode_eq

public theorem step_Ldursb : Forms.LoadStore.Ldursb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldursb.D)
    (fun x : Forms.LoadStore.Ldursb.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursb.decode_eq

public theorem step_Ldursh : Forms.LoadStore.Ldursh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldursh.D)
    (fun x : Forms.LoadStore.Ldursh.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursh.decode_eq

public theorem step_Ldursw : Forms.LoadStore.Ldursw.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ldursw.D)
    (fun x : Forms.LoadStore.Ldursw.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursw.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Ldursw.decode_eq

public theorem step_Stur : Forms.LoadStore.Stur.data.Step :=
  eod_step (D2 := Forms.LoadStore.Stur.D)
    (fun x : Forms.LoadStore.Stur.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Stur.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Stur.decode_eq

public theorem step_Sturb : Forms.LoadStore.Sturb.data.Step :=
  eod_step (D2 := Forms.LoadStore.Sturb.D)
    (fun x : Forms.LoadStore.Sturb.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Sturb.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Sturb.decode_eq

public theorem step_Sturh : Forms.LoadStore.Sturh.data.Step :=
  eod_step (D2 := Forms.LoadStore.Sturh.D)
    (fun x : Forms.LoadStore.Sturh.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Sturh.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled.Sturh.decode_eq

public theorem step_LdrImmU : Forms.LoadStore.LdrImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrImmU.execSpec)
    (fun x : Forms.LoadStore.LdrImmU.Fields => (⟨x.v, x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrImmU.decode_eq_eod

public theorem step_LdrbImmU : Forms.LoadStore.LdrbImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrbImmU.execSpec)
    (fun x : Forms.LoadStore.LdrbImmU.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrbImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrbImmU.decode_eq_eod

public theorem step_LdrhImmU : Forms.LoadStore.LdrhImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrhImmU.execSpec)
    (fun x : Forms.LoadStore.LdrhImmU.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrhImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrhImmU.decode_eq_eod

public theorem step_LdrsbImmU : Forms.LoadStore.LdrsbImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrsbImmU.execSpec)
    (fun x : Forms.LoadStore.LdrsbImmU.Fields => (⟨x.v, x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrsbImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrsbImmU.decode_eq_eod

public theorem step_LdrshImmU : Forms.LoadStore.LdrshImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrshImmU.execSpec)
    (fun x : Forms.LoadStore.LdrshImmU.Fields => (⟨x.v, x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrshImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrshImmU.decode_eq_eod

public theorem step_LdrswImmU : Forms.LoadStore.LdrswImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.LdrswImmU.execSpec)
    (fun x : Forms.LoadStore.LdrswImmU.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrswImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.LdrswImmU.decode_eq_eod

public theorem step_StrImmU : Forms.LoadStore.StrImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.StrImmU.execSpec)
    (fun x : Forms.LoadStore.StrImmU.Fields => (⟨x.v, x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrImmU.decode_eq_eod

public theorem step_StrbImmU : Forms.LoadStore.StrbImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.StrbImmU.execSpec)
    (fun x : Forms.LoadStore.StrbImmU.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrbImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrbImmU.decode_eq_eod

public theorem step_StrhImmU : Forms.LoadStore.StrhImmU.data.Step :=
  bti_step (P2 := Forms.LoadStore.StrhImmU.execSpec)
    (fun x : Forms.LoadStore.StrhImmU.Fields => (⟨x.imm12, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrhImmU.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned.StrhImmU.decode_eq_eod

public theorem step_LdrImmPost : Forms.LoadStore.LdrImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrImmPost.D)
    (fun x : Forms.LoadStore.LdrImmPost.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrImmPost.decode_eq

public theorem step_LdrImmPre : Forms.LoadStore.LdrImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrImmPre.D)
    (fun x : Forms.LoadStore.LdrImmPre.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrImmPre.decode_eq

public theorem step_LdrbImmPost : Forms.LoadStore.LdrbImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrbImmPost.D)
    (fun x : Forms.LoadStore.LdrbImmPost.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrbImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrbImmPost.decode_eq

public theorem step_LdrbImmPre : Forms.LoadStore.LdrbImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrbImmPre.D)
    (fun x : Forms.LoadStore.LdrbImmPre.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrbImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrbImmPre.decode_eq

public theorem step_LdrhImmPost : Forms.LoadStore.LdrhImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrhImmPost.D)
    (fun x : Forms.LoadStore.LdrhImmPost.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrhImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrhImmPost.decode_eq

public theorem step_LdrhImmPre : Forms.LoadStore.LdrhImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrhImmPre.D)
    (fun x : Forms.LoadStore.LdrhImmPre.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrhImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrhImmPre.decode_eq

public theorem step_LdrsbImmPost : Forms.LoadStore.LdrsbImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrsbImmPost.D)
    (fun x : Forms.LoadStore.LdrsbImmPost.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrsbImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrsbImmPost.decode_eq

public theorem step_LdrsbImmPre : Forms.LoadStore.LdrsbImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrsbImmPre.D)
    (fun x : Forms.LoadStore.LdrsbImmPre.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrsbImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrsbImmPre.decode_eq

public theorem step_LdrshImmPost : Forms.LoadStore.LdrshImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrshImmPost.D)
    (fun x : Forms.LoadStore.LdrshImmPost.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrshImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA.LdrshImmPost.decode_eq

public theorem step_LdrshImmPre : Forms.LoadStore.LdrshImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrshImmPre.D)
    (fun x : Forms.LoadStore.LdrshImmPre.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrshImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrshImmPre.decode_eq

public theorem step_LdrswImmPost : Forms.LoadStore.LdrswImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrswImmPost.D)
    (fun x : Forms.LoadStore.LdrswImmPost.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrswImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrswImmPost.decode_eq

public theorem step_LdrswImmPre : Forms.LoadStore.LdrswImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.LdrswImmPre.D)
    (fun x : Forms.LoadStore.LdrswImmPre.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrswImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.LdrswImmPre.decode_eq

public theorem step_StrImmPost : Forms.LoadStore.StrImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrImmPost.D)
    (fun x : Forms.LoadStore.StrImmPost.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrImmPost.decode_eq

public theorem step_StrImmPre : Forms.LoadStore.StrImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrImmPre.D)
    (fun x : Forms.LoadStore.StrImmPre.Fields => (⟨x.v, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrImmPre.decode_eq

public theorem step_StrbImmPost : Forms.LoadStore.StrbImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrbImmPost.D)
    (fun x : Forms.LoadStore.StrbImmPost.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrbImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrbImmPost.decode_eq

public theorem step_StrbImmPre : Forms.LoadStore.StrbImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrbImmPre.D)
    (fun x : Forms.LoadStore.StrbImmPre.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrbImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrbImmPre.decode_eq

public theorem step_StrhImmPost : Forms.LoadStore.StrhImmPost.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrhImmPost.D)
    (fun x : Forms.LoadStore.StrhImmPost.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrhImmPost.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrhImmPost.decode_eq

public theorem step_StrhImmPre : Forms.LoadStore.StrhImmPre.data.Step :=
  eod_step (D2 := Forms.LoadStore.StrhImmPre.D)
    (fun x : Forms.LoadStore.StrhImmPre.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrhImmPre.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB.StrhImmPre.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreSingle
