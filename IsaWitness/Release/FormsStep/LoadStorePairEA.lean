/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepLoadStorePairEA
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-! # Release.FormsStep.LoadStorePairEA: FormData.Step for 7 ExclPair + AtomicPair -/
set_option autoImplicit false
namespace IsaWitness.Release.FormsStep.LoadStorePairEA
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

private theorem cuStep_eq (site : Nat) (ov bti : Bool) (k1 k2 : Bool → Prog)
    (hk : ∀ u, k1 u = k2 u) :
    Forms.Impl.LdstKit.ExclStoreCU.cuStep site ov bti k1 =
      IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.cuStep
        site ov bti k2 := by
  unfold Forms.Impl.LdstKit.ExclStoreCU.cuStep
    IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.cuStep
  cases ov
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hk false
  · simp only [↓reduceIte]; congr 1; funext rank
    unfold Forms.Impl.LdstKit.pairAction
      IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit.pairAction
    by_cases h0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp only [h0, ↓reduceIte]; cases bti <;> rfl
    · by_cases h1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; cases bti <;> rfl
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; exact hk true

public theorem step_LDXP : Forms.LoadStore.Exclusive.LDXP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.LDXP.prog)
    (fun x : Forms.LoadStore.Exclusive.LDXP.Fields => (⟨x.sz, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDXP.Fields))
    (fun _ => rfl)
    (fun b x => by
      unfold Forms.LoadStore.Exclusive.LDXP.prog
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDXP.prog
      unfold Forms.Impl.LdstKit.ExclPairLoad.exclLoadPairCUProg
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit.exclLoadPairCUProg
      exact cuStep_eq _ _ _ _ _ fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDXP.decode_eq

public theorem step_LDAXP : Forms.LoadStore.Exclusive.LDAXP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.LDAXP.prog)
    (fun x : Forms.LoadStore.Exclusive.LDAXP.Fields => (⟨x.sz, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDAXP.Fields))
    (fun _ => rfl)
    (fun b x => by
      unfold Forms.LoadStore.Exclusive.LDAXP.prog
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDAXP.prog
      unfold Forms.Impl.LdstKit.ExclPairLoad.exclLoadPairCUProg
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit.exclLoadPairCUProg
      exact cuStep_eq _ _ _ _ _ fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDAXP.decode_eq

public theorem step_STXP : Forms.LoadStore.Exclusive.STXP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STXP.prog)
    (fun x : Forms.LoadStore.Exclusive.STXP.Fields => (⟨x.sz, x.Rs, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STXP.Fields))
    (fun _ => rfl)
    (fun b x => by
      unfold Forms.LoadStore.Exclusive.STXP.prog
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STXP.prog
      unfold Forms.Impl.LdstKit.ExclPair.exclStorePairCUProg
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit.exclStorePairCUProg
      exact cuStep_eq _ _ _ _ _ fun _ => cuStep_eq _ _ _ _ _ fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STXP.decode_eq

public theorem step_STLXP : Forms.LoadStore.Exclusive.STLXP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Exclusive.STLXP.prog)
    (fun x : Forms.LoadStore.Exclusive.STLXP.Fields => (⟨x.sz, x.Rs, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STLXP.Fields))
    (fun _ => rfl)
    (fun b x => by
      unfold Forms.LoadStore.Exclusive.STLXP.prog
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STLXP.prog
      unfold Forms.Impl.LdstKit.ExclPair.exclStorePairCUProg
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit.exclStorePairCUProg
      exact cuStep_eq _ _ _ _ _ fun _ => cuStep_eq _ _ _ _ _ fun _ => rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.STLXP.decode_eq

public theorem step_LDCLRP : Forms.LoadStore.Atomic.LDCLRP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDCLRP.prog)
    (fun x : Forms.LoadStore.Atomic.LDCLRP.Fields => (⟨x.A, x.R, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDCLRP.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDCLRP.decode_eq

public theorem step_LDSETP : Forms.LoadStore.Atomic.LDSETP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.LDSETP.prog)
    (fun x : Forms.LoadStore.Atomic.LDSETP.Fields => (⟨x.A, x.R, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDSETP.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.LDSETP.decode_eq

public theorem step_SWPP : Forms.LoadStore.Atomic.SWPP.data.Step :=
  eod_step (D2 := Forms.LoadStore.Atomic.SWPP.prog)
    (fun x : Forms.LoadStore.Atomic.SWPP.Fields => (⟨x.A, x.R, x.Rt2, x.Rn, x.Rt⟩ :
        IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.SWPP.Fields))
    (fun _ => rfl) (fun b _ => by cases b <;> rfl)
    IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA.SWPP.decode_eq

end IsaWitness.Release.FormsStep.LoadStorePairEA
