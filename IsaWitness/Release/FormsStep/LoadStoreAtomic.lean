/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreAtomic
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStoreAtomic: FormData.Step for 30 LoadStore.Atomic forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreAtomic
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

public theorem step_CAS : Forms.LoadStore.Atomic.CAS.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.CAS.execSpec)
    (fun x : Forms.LoadStore.Atomic.CAS.Fields => (⟨x.sf, x.L, x.Rs, x.o0, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CAS.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CAS.decode_eq_eod

public theorem step_CASB : Forms.LoadStore.Atomic.CASB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.CASB.execSpec)
    (fun x : Forms.LoadStore.Atomic.CASB.Fields => (⟨x.L, x.Rs, x.o0, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CASB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CASB.decode_eq_eod

public theorem step_CASH : Forms.LoadStore.Atomic.CASH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.CASH.execSpec)
    (fun x : Forms.LoadStore.Atomic.CASH.Fields => (⟨x.L, x.Rs, x.o0, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CASH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.CASH.decode_eq_eod

public theorem step_SWP : Forms.LoadStore.Atomic.SWP.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.SWP.execSpec)
    (fun x : Forms.LoadStore.Atomic.SWP.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWP.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWP.decode_eq_eod

public theorem step_SWPB : Forms.LoadStore.Atomic.SWPB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.SWPB.execSpec)
    (fun x : Forms.LoadStore.Atomic.SWPB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWPB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWPB.decode_eq_eod

public theorem step_SWPH : Forms.LoadStore.Atomic.SWPH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Atomic.SWPH.execSpec)
    (fun x : Forms.LoadStore.Atomic.SWPH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWPH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic1.SWPH.decode_eq_eod

public theorem step_LDADD : Forms.LoadStore.Atomic.LDADD.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDADD.prog)
    (fun x : Forms.LoadStore.Atomic.LDADD.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADD.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADD.decode_eq

public theorem step_LDADDB : Forms.LoadStore.Atomic.LDADDB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDADDB.prog)
    (fun x : Forms.LoadStore.Atomic.LDADDB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADDB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADDB.decode_eq

public theorem step_LDADDH : Forms.LoadStore.Atomic.LDADDH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDADDH.prog)
    (fun x : Forms.LoadStore.Atomic.LDADDH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADDH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDADDH.decode_eq

public theorem step_LDCLR : Forms.LoadStore.Atomic.LDCLR.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDCLR.prog)
    (fun x : Forms.LoadStore.Atomic.LDCLR.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDCLR.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2a.LDCLR.decode_eq

public theorem step_LDCLRB : Forms.LoadStore.Atomic.LDCLRB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDCLRB.prog)
    (fun x : Forms.LoadStore.Atomic.LDCLRB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDCLRB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDCLRB.decode_eq

public theorem step_LDCLRH : Forms.LoadStore.Atomic.LDCLRH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDCLRH.prog)
    (fun x : Forms.LoadStore.Atomic.LDCLRH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDCLRH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDCLRH.decode_eq

public theorem step_LDEOR : Forms.LoadStore.Atomic.LDEOR.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDEOR.prog)
    (fun x : Forms.LoadStore.Atomic.LDEOR.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDEOR.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDEOR.decode_eq

public theorem step_LDEORB : Forms.LoadStore.Atomic.LDEORB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDEORB.prog)
    (fun x : Forms.LoadStore.Atomic.LDEORB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDEORB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2b.LDEORB.decode_eq

public theorem step_LDEORH : Forms.LoadStore.Atomic.LDEORH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDEORH.prog)
    (fun x : Forms.LoadStore.Atomic.LDEORH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDEORH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDEORH.decode_eq

public theorem step_LDSET : Forms.LoadStore.Atomic.LDSET.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSET.prog)
    (fun x : Forms.LoadStore.Atomic.LDSET.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSET.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSET.decode_eq

public theorem step_LDSETB : Forms.LoadStore.Atomic.LDSETB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSETB.prog)
    (fun x : Forms.LoadStore.Atomic.LDSETB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSETB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSETB.decode_eq

public theorem step_LDSETH : Forms.LoadStore.Atomic.LDSETH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSETH.prog)
    (fun x : Forms.LoadStore.Atomic.LDSETH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSETH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2c.LDSETH.decode_eq

public theorem step_LDSMAX : Forms.LoadStore.Atomic.LDSMAX.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMAX.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMAX.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAX.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAX.decode_eq

public theorem step_LDSMAXB : Forms.LoadStore.Atomic.LDSMAXB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMAXB.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMAXB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAXB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAXB.decode_eq

public theorem step_LDSMAXH : Forms.LoadStore.Atomic.LDSMAXH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMAXH.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMAXH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAXH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMAXH.decode_eq

public theorem step_LDSMIN : Forms.LoadStore.Atomic.LDSMIN.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMIN.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMIN.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMIN.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2d.LDSMIN.decode_eq

public theorem step_LDSMINB : Forms.LoadStore.Atomic.LDSMINB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMINB.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMINB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDSMINB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDSMINB.decode_eq

public theorem step_LDSMINH : Forms.LoadStore.Atomic.LDSMINH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSMINH.prog)
    (fun x : Forms.LoadStore.Atomic.LDSMINH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDSMINH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDSMINH.decode_eq

public theorem step_LDUMAX : Forms.LoadStore.Atomic.LDUMAX.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMAX.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMAX.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDUMAX.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDUMAX.decode_eq

public theorem step_LDUMAXB : Forms.LoadStore.Atomic.LDUMAXB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMAXB.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMAXB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDUMAXB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2e.LDUMAXB.decode_eq

public theorem step_LDUMAXH : Forms.LoadStore.Atomic.LDUMAXH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMAXH.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMAXH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMAXH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMAXH.decode_eq

public theorem step_LDUMIN : Forms.LoadStore.Atomic.LDUMIN.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMIN.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMIN.Fields => (⟨x.sf, x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMIN.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMIN.decode_eq

public theorem step_LDUMINB : Forms.LoadStore.Atomic.LDUMINB.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMINB.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMINB.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMINB.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMINB.decode_eq

public theorem step_LDUMINH : Forms.LoadStore.Atomic.LDUMINH.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDUMINH.prog)
    (fun x : Forms.LoadStore.Atomic.LDUMINH.Fields => (⟨x.A, x.R, x.Rs, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMINH.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomic2f.LDUMINH.decode_eq

end IsaWitness.Release.FormsStep.LoadStoreAtomic
