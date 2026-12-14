/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStoreOrderedB
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStoreOrderedB: FormData.Step for 9 Ordered unscaled forms -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStoreOrderedB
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

public theorem step_LDAPUR : Forms.LoadStore.Ordered.LDAPUR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPUR.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPUR.Fields => (⟨x.sf, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPUR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPUR.decode_eq_eod

public theorem step_LDAPURB : Forms.LoadStore.Ordered.LDAPURB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPURB.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPURB.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURB.decode_eq_eod

public theorem step_LDAPURH : Forms.LoadStore.Ordered.LDAPURH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPURH.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPURH.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURH.decode_eq_eod

public theorem step_LDAPURSB : Forms.LoadStore.Ordered.LDAPURSB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPURSB.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPURSB.Fields => (⟨x.opc0, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSB.decode_eq_eod

public theorem step_LDAPURSH : Forms.LoadStore.Ordered.LDAPURSH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPURSH.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPURSH.Fields => (⟨x.opc0, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSH.decode_eq_eod

public theorem step_LDAPURSW : Forms.LoadStore.Ordered.LDAPURSW.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.LDAPURSW.execSpec)
    (fun x : Forms.LoadStore.Ordered.LDAPURSW.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSW.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.LDAPURSW.decode_eq_eod

public theorem step_STLUR : Forms.LoadStore.Ordered.STLUR.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLUR.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLUR.Fields => (⟨x.sf, x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLUR.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLUR.decode_eq_eod

public theorem step_STLURB : Forms.LoadStore.Ordered.STLURB.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLURB.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLURB.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLURB.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLURB.decode_eq_eod

public theorem step_STLURH : Forms.LoadStore.Ordered.STLURH.data.Step :=
  bti_step (P2 := Forms.LoadStore.Ordered.STLURH.execSpec)
    (fun x : Forms.LoadStore.Ordered.STLURH.Fields => (⟨x.imm9, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLURH.Fields))
    (fun _ => rfl) (fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedB.STLURH.decode_eq_eod

end IsaWitness.Release.FormsStep.LoadStoreOrderedB
