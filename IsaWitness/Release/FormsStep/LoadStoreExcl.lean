/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreExcl
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStoreExcl: FormData.Step for 12 Exclusive single-reg forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreExcl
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

private theorem cuStep_eq (site : Nat) (ov b : Bool) (k1 k2 : Bool → Prog)
    (hk : ∀ u, k1 u = k2 u) :
    Forms.Impl.LdstKit.ExclStoreCU.cuStep site ov b k1 =
      IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.cuStep site ov b k2 := by
  unfold Forms.Impl.LdstKit.ExclStoreCU.cuStep
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.cuStep
  split
  · congr 1; funext rank
    unfold Forms.Impl.LdstKit.pairAction
      IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.pairAction
    by_cases h0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp only [h0, ↓reduceIte]; cases b <;> rfl
    · by_cases h1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; cases b <;> rfl
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; exact hk true
  · exact hk false

private theorem exclStoreCUProg_eq (b acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) :
    Forms.Impl.LdstKit.ExclStoreCU.exclStoreCUProg b acqrel dsz Rn Rs Rt =
      IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.exclStoreCUProg
        b acqrel dsz Rn Rs Rt :=
  cuStep_eq _ _ _ _ _ fun _ => cuStep_eq _ _ _ _ _ fun _ => by cases b <;> rfl

public theorem step_LDXR : Forms.LoadStore.Exclusive.LDXR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDXR.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDXR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXR.decode_eq_eod

public theorem step_LDXRB : Forms.LoadStore.Exclusive.LDXRB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDXRB.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDXRB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXRB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXRB.decode_eq_eod

public theorem step_LDXRH : Forms.LoadStore.Exclusive.LDXRH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDXRH.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDXRH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXRH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDXRH.decode_eq_eod

public theorem step_LDAXR : Forms.LoadStore.Exclusive.LDAXR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDAXR.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDAXR.Fields => (⟨x.sf, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXR.decode_eq_eod

public theorem step_LDAXRB : Forms.LoadStore.Exclusive.LDAXRB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDAXRB.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDAXRB.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXRB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXRB.decode_eq_eod

public theorem step_LDAXRH : Forms.LoadStore.Exclusive.LDAXRH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Exclusive.LDAXRH.execSpec)
    (fun x : Forms.LoadStore.Exclusive.LDAXRH.Fields => (⟨x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXRH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1.LDAXRH.decode_eq_eod

public theorem step_STXR : Forms.LoadStore.Exclusive.STXR.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STXR.prog)
    (fun x : Forms.LoadStore.Exclusive.STXR.Fields => (⟨x.sf, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXR.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXR.decode_eq

public theorem step_STXRB : Forms.LoadStore.Exclusive.STXRB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STXRB.prog)
    (fun x : Forms.LoadStore.Exclusive.STXRB.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXRB.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXRB.decode_eq

public theorem step_STXRH : Forms.LoadStore.Exclusive.STXRH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STXRH.prog)
    (fun x : Forms.LoadStore.Exclusive.STXRH.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXRH.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STXRH.decode_eq

public theorem step_STLXR : Forms.LoadStore.Exclusive.STLXR.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STLXR.prog)
    (fun x : Forms.LoadStore.Exclusive.STLXR.Fields => (⟨x.sf, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXR.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXR.decode_eq

public theorem step_STLXRB : Forms.LoadStore.Exclusive.STLXRB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STLXRB.prog)
    (fun x : Forms.LoadStore.Exclusive.STLXRB.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXRB.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXRB.decode_eq

public theorem step_STLXRH : Forms.LoadStore.Exclusive.STLXRH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STLXRH.prog)
    (fun x : Forms.LoadStore.Exclusive.STLXRH.Fields => (⟨x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXRH.Fields))
    (fun _ => rfl)
    (fun b _ => by exact exclStoreCUProg_eq b _ _ _ _ _)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2.STLXRH.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreExcl
