/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreOrderedA
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStoreOrderedA: FormData.Step for 15 LoadStore.Ordered forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreOrderedA
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit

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

public theorem step_LDAR : Forms.LoadStore.Ordered.LDAR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAR.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAR.decode_eq_eod

public theorem step_LDARB : Forms.LoadStore.Ordered.LDARB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDARB.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDARB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDARB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDARB.decode_eq_eod

public theorem step_LDARH : Forms.LoadStore.Ordered.LDARH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDARH.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDARH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDARH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDARH.decode_eq_eod

public theorem step_LDLAR : Forms.LoadStore.Ordered.LDLAR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDLAR.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDLAR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLAR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLAR.decode_eq_eod

public theorem step_LDLARB : Forms.LoadStore.Ordered.LDLARB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDLARB.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDLARB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLARB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLARB.decode_eq_eod

public theorem step_LDLARH : Forms.LoadStore.Ordered.LDLARH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDLARH.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDLARH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLARH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDLARH.decode_eq_eod

public theorem step_LDAPR : Forms.LoadStore.Ordered.LDAPR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPR.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAPR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAPR.decode_eq_eod

public theorem step_LDAPRB : Forms.LoadStore.Ordered.LDAPRB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPRB.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPRB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAPRB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1.LDAPRB.decode_eq_eod

public theorem step_LDAPRH : Forms.LoadStore.Ordered.LDAPRH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPRH.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPRH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.LDAPRH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.LDAPRH.decode_eq_eod

public theorem step_STLR : Forms.LoadStore.Ordered.STLR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLR.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLR.decode_eq_eod

public theorem step_STLRB : Forms.LoadStore.Ordered.STLRB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLRB.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLRB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLRB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLRB.decode_eq_eod

public theorem step_STLRH : Forms.LoadStore.Ordered.STLRH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLRH.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLRH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLRH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLRH.decode_eq_eod

public theorem step_STLLR : Forms.LoadStore.Ordered.STLLR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLLR.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLLR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLR.decode_eq_eod

public theorem step_STLLRB : Forms.LoadStore.Ordered.STLLRB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLLRB.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLLRB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLRB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLRB.decode_eq_eod

public theorem step_STLLRH : Forms.LoadStore.Ordered.STLLRH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLLRH.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLLRH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLRH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2.STLLRH.decode_eq_eod

end IsaWitness.Release.FormsStep.LoadStoreOrderedA
