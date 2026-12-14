/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreLS64
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Core.Export.LS64Frame

/-! # Release.FormsStep.LoadStoreLS64: FormData.Step for 4 LS64 forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreLS64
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

public theorem step_Ld64b : Forms.LoadStore.Ld64b.data.Step :=
  eod_step (D2 := Forms.LoadStore.Ld64b.D)
    (fun x : Forms.LoadStore.Ld64b.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.Ld64b.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.Ld64b.decode_eq

public theorem step_St64b : Forms.LoadStore.St64b.data.Step :=
  eod_step (D2 := Forms.LoadStore.St64b.D)
    (fun x : Forms.LoadStore.St64b.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64b.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64b.decode_eq

public theorem step_St64bv : Forms.LoadStore.St64bv.data.Step :=
  eod_step (D2 := Forms.LoadStore.St64bv.D)
    (fun x : Forms.LoadStore.St64bv.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64bv.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64bv.decode_eq

public theorem step_St64bv0 : Forms.LoadStore.St64bv0.data.Step :=
  eod_step (D2 := Forms.LoadStore.St64bv0.D)
    (fun x : Forms.LoadStore.St64bv0.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64bv0.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLS64.St64bv0.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreLS64
