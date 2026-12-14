/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.Calls
import IsaWitness.Forms.System.Missing11Valid
public import IsaWitness.Forms.Kit.Raises.Table

/-!
# Per-form `ProgSeeClean` for all 18 SEE-raising forms in `fullData` (D989)

Proves `ProgSeeClean` for all 18 forms in `SeeCleanData.seeRaiserForms18` (the 14
`SeeRetry.seeRaiserForms` + the 4 `SimdScaled{To,From}Fixed.*Scalar` forms):
- 6 System forms: `Autia`, `Autib`, `PaciaHint`, `PacibHint`, `Hint`, `MsrImmediate`
- 4 VectorArithmetic forms: `Rshrn`, `SqrshrnVector`, `UqrshrnVector`, `SqrshrunVector`
- 8 ScalarFP forms: `Fcvtzs{Vector,Scalar}`, `Fcvtzu{Vector,Scalar}`,
  `Scvtf{Vector,Scalar}`, `Ucvtf{Vector,Scalar}`

Each form's SEE raise occurs directly after `decodePrefix` (which writes only `Register.SEE`),
before any `call` or other register write; all non-SEE branches are closed by `rk_walk` at
`SeeCleanData.seeFreeKinds` + `calls_ok` with `CallKind.query ∉ calls`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace IsaWitness.Forms.Table.SeeCleanRaisers
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Impl

attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

@[expose] public section

/-- A program none of whose raises (own or through a non-query call) is `Error_See`. -/
inductive ProgNoSee : Prog → Prop where
  | done : ProgNoSee .done
  | setRegs {g fp k} : ProgNoSee k → ProgNoSee (.setRegs g fp k)
  | bump {site k} : ProgNoSee k → ProgNoSee (.bump site k)
  | skip {ks k} : ProgNoSee k → ProgNoSee (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ v, ProgNoSee (k v)) → ProgNoSee (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
      (∀ v, ProgNoSee (k v)) → ProgNoSee (.choose site u k)
  | test {c t e} : ProgNoSee t → ProgNoSee e → ProgNoSee (.test c t e)
  | call {α : Type} {c : State → Call α} {k : α → Prog} :
      (∀ s, (c s).kind ≠ .query) → (∀ v, ProgNoSee (k v)) → ProgNoSee (.call c k)
  | raise {e : State → exception} :
      (∀ s, IsSEE (e s) = false) → ProgNoSee (.raise e)

/-- A program whose `Error_See` raises happen before any call, after writes to `SEE` only. -/
inductive ProgSeeClean : Prog → Prop where
  | done : ProgSeeClean .done
  | setRegsSee {g fp k} : (∀ s, Footprint.Frames [.bInt .SEE] (g s)) → ProgSeeClean k →
      ProgSeeClean (.setRegs g fp k)
  | setRegs {g fp k} : ProgNoSee k → ProgSeeClean (.setRegs g fp k)
  | bump {site k} : ProgSeeClean k → ProgSeeClean (.bump site k)
  | skip {ks k} : ProgSeeClean k → ProgSeeClean (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ v, ProgSeeClean (k v)) → ProgSeeClean (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
      (∀ v, ProgSeeClean (k v)) → ProgSeeClean (.choose site u k)
  | test {c t e} : ProgSeeClean t → ProgSeeClean e → ProgSeeClean (.test c t e)
  | call {α : Type} {c : State → Call α} {k : α → Prog} :
      (∀ s, (c s).kind ≠ .query) → (∀ v, ProgNoSee (k v)) → ProgSeeClean (.call c k)
  | raise {e : State → exception} : ProgSeeClean (.raise e)

end

private theorem see_not_mem_seeFreeKinds : RaiseKind.see ∉ seeFreeKinds := by decide

private theorem ProgNoSee.of_raises_calls {ks : List RaiseKind} {cs : List CallKind}
    (hks : RaiseKind.see ∉ ks) (hcs : CallKind.query ∉ cs)
    {p : Prog} (h : p.Raises ks) (hC : p.Calls cs) : ProgNoSee p := by
  induction h with
  | done => exact .done
  | setRegs _ ih => cases hC with | setRegs h => exact .setRegs (ih h)
  | bump _ ih => cases hC with | bump h => exact .bump (ih h)
  | skip _ ih => cases hC with | skip h => exact .skip (ih h)
  | peek _ ih => cases hC with | peek h => exact .peek fun v => ih v (h v)
  | choose _ ih => cases hC with | choose h => exact .choose fun v => ih v (h v)
  | test _ _ iht ihe => cases hC with | test h1 h2 => exact .test (iht h1) (ihe h2)
  | call _ ih =>
    cases hC with
    | call hk h => exact .call (fun s hq => hcs (hq ▸ hk s)) fun v => ih v (h v)
  | @raise e hr =>
    refine .raise fun s => ?_
    have h1 := hr s
    cases hE : e s <;> rw [hE] at h1 <;> first | rfl | exact absurd h1 hks

private theorem ProgSeeClean.of_noSee {p : Prog} (h : ProgNoSee p) : ProgSeeClean p := by
  cases h with
  | done => exact .done
  | setRegs hk => exact .setRegs hk
  | bump hk => exact .bump (ProgSeeClean.of_noSee hk)
  | skip hk => exact .skip (ProgSeeClean.of_noSee hk)
  | peek hk => exact .peek fun v => ProgSeeClean.of_noSee (hk v)
  | choose hk => exact .choose fun v => ProgSeeClean.of_noSee (hk v)
  | test ht he => exact .test (ProgSeeClean.of_noSee ht) (ProgSeeClean.of_noSee he)
  | call hq hk => exact .call hq hk
  | raise _ => exact .raise

private theorem seeClean_rest {cs : List CallKind} (hq : CallKind.query ∉ cs) {p : Prog}
    (hR : p.Raises seeFreeKinds) (hC : p.Calls cs) : ProgSeeClean p :=
  ProgSeeClean.of_noSee (ProgNoSee.of_raises_calls see_not_mem_seeFreeKinds hq hR hC)

private theorem see_frames (see : Int) :
    Footprint.Frames [.bInt .SEE] (fun r => Register.SEE.set see r) := by
  intro r
  change Loc.copy (.bInt .SEE) r { r with bank_Int := RegMap.set r.bank_Int .SEE see } = r
  simp only [Loc.copy]
  cases r
  congr 1
  funext x
  unfold RegMap.set
  split <;> simp_all

private theorem seeClean_bumps (ks : List Nat) {p : Prog} (h : ProgSeeClean p) :
    ProgSeeClean (Std.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact .bump ih

private theorem seeClean_decodePrefix {see : Int} {ks : List Nat} {p : Prog}
    (h : ProgSeeClean p) : ProgSeeClean (Std.BtiStep.decodePrefix see ks p) :=
  .setRegsSee (fun _ => see_frames see) (seeClean_bumps ks h)

private theorem calls_bumps_inv {cs : List CallKind} (ks : List Nat) {p : Prog}
    (h : (Std.BtiStep.bumps ks p).Calls cs) : p.Calls cs := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    change (Prog.bump k (Std.BtiStep.bumps ks p)).Calls cs at h
    cases h
    exact ih ‹_›

private theorem calls_decodePrefix_inv {cs : List CallKind} {see : Int} {ks : List Nat} {p : Prog}
    (h : (Std.BtiStep.decodePrefix see ks p).Calls cs) : p.Calls cs := by
  unfold Std.BtiStep.decodePrefix at h
  cases h
  exact calls_bumps_inv ks ‹_›

/-! ## Group 1: System (6 forms) -/

private theorem sc_Autia : Forms.System.Autia.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.System.Autia.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Autia.data.calls := by decide
  revert hC
  simp only [Forms.System.Autia.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.System.Autia.body Forms.System.PacHint.body at hC ⊢
    split
    · exact .raise
    · simp only [*] at hC
      exact seeClean_rest hq (by rk_walk) hC

private theorem sc_Autib : Forms.System.Autib.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.System.Autib.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Autib.data.calls := by decide
  revert hC
  simp only [Forms.System.Autib.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.System.Autib.body Forms.System.PacHint.body at hC ⊢
    split
    · exact .raise
    · simp only [*] at hC
      exact seeClean_rest hq (by rk_walk) hC

private theorem sc_PaciaHint : Forms.System.PaciaHint.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.System.PaciaHint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.PaciaHint.data.calls := by decide
  revert hC
  simp only [Forms.System.PaciaHint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.System.PaciaHint.program Forms.System.PacAddHint.program Option.elim at hC ⊢
    split
    · simp only [*] at hC
      exact seeClean_rest hq (by rk_walk) hC
    · exact .raise

private theorem sc_PacibHint : Forms.System.PacibHint.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.System.PacibHint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.PacibHint.data.calls := by decide
  revert hC
  simp only [Forms.System.PacibHint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.System.PacibHint.program Forms.System.PacAddHint.program Option.elim at hC ⊢
    split
    · simp only [*] at hC
      exact seeClean_rest hq (by rk_walk) hC
    · exact .raise

private theorem sc_Hint : Forms.System.Hint.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.System.Hint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Hint.data.calls := by decide
  revert hC
  simp only [Forms.System.Hint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.System.Hint.body at hC ⊢
    split
    · simp only [*] at hC; exact seeClean_rest hq (by rk_walk) hC
    · simp only [*] at hC; exact seeClean_rest hq (by rk_walk) hC
    · simp only [*] at hC; exact seeClean_rest hq (by rk_walk) hC
    · exact .raise
    · simp only [*] at hC; exact seeClean_rest hq (by rk_walk) hC

private theorem sc_MsrImmediate :
    IsaWitness.Forms.System.Missing11.MsrImmediate.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := IsaWitness.Forms.System.Missing11.MsrImmediate.structural_ok.calls_ok c hc real x
  have hq : CallKind.query ∉ IsaWitness.Forms.System.Missing11.MsrImmediate.data.calls := by decide
  revert hC
  simp only [IsaWitness.Forms.System.Missing11.MsrImmediate.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold IsaWitness.Forms.System.Missing11.MsrImmediate.body at hC ⊢
    split
    · exact .raise
    · simp only [*] at hC
      exact seeClean_rest hq (by
        unfold IsaWitness.Forms.System.Missing11.MsrImmediate.complete
          IsaWitness.Forms.System.Missing11.MsrImmediate.continuation
          IsaWitness.Forms.System.Missing11.MsrImmediate.selected
          IsaWitness.Forms.System.Missing11.MsrImmediate.featureGate
          IsaWitness.Forms.System.Missing11.MsrImmediate.daif
          IsaWitness.Forms.System.Missing11.MsrImmediate.daifTrap
          IsaWitness.Forms.System.Missing11.MsrImmediate.trapThen
          IsaWitness.Forms.System.Missing11.MsrImmediate.writePState
          IsaWitness.Forms.System.Missing11.undefinedExit
        rk_walk) hC

/-! ## Group 2: VectorArithmetic (4 forms) -/

private theorem sc_Rshrn : Forms.VectorArithmetic.Rshrn.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.VectorArithmetic.Rshrn.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.Rshrn.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.Rshrn.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.VectorArithmetic.Rshrn.body at hC ⊢
    split
    · exact .raise
    · simp only [*, ↓reduceIte] at hC
      exact seeClean_rest hq (by rk_walk) hC

private theorem sc_SqrshrnVector :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.VectorArithmetic.SqrshrnVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.SqrshrnVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.SqrshrnVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.VectorArithmetic.SqrshrnVector.body at hC ⊢
    split
    · exact .raise
    · simp only [*, ↓reduceIte] at hC
      exact seeClean_rest hq (by rk_walk) hC

private theorem sc_UqrshrnVector :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.VectorArithmetic.UqrshrnVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.UqrshrnVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.UqrshrnVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.VectorArithmetic.UqrshrnVector.body at hC ⊢
    split
    · exact .raise
    · simp only [*, ↓reduceIte] at hC
      exact seeClean_rest hq (by rk_walk) hC

private theorem sc_SqrshrunVector :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.VectorArithmetic.SqrshrunVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.SqrshrunVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.SqrshrunVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.VectorArithmetic.SqrshrunVector.body at hC ⊢
    split
    · exact .raise
    · simp only [*, ↓reduceIte] at hC
      exact seeClean_rest hq (by rk_walk) hC

/-! ## Group 3: ScalarFP (8 forms: 4 ToFixed + 4 FromFixed) -/

private theorem toFixed_converted_seeClean (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3)
    {cs : List CallKind} (hq : CallKind.query ∉ cs)
    (hC : (Forms.ScalarFP.SimdScaledToFixed.converted real bti vector wide unsigned d n hi lo).Calls
      cs) :
    ProgSeeClean
      (Forms.ScalarFP.SimdScaledToFixed.converted real bti vector wide unsigned d n hi lo) := by
  unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
  split
  · exact .raise
  · simp only [*] at hC
    exact seeClean_rest hq (by rk_walk) hC

private theorem fromFixed_converted_seeClean (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3)
    {cs : List CallKind} (hq : CallKind.query ∉ cs)
    (hC : (Forms.ScalarFP.SimdScaledFromFixed.converted real bti vector wide unsigned d n hi
      lo).Calls cs) :
    ProgSeeClean
      (Forms.ScalarFP.SimdScaledFromFixed.converted real bti vector wide unsigned d n hi lo) := by
  unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
  split
  · exact .raise
  · simp only [*] at hC
    exact seeClean_rest hq (by rk_walk) hC

private theorem ofLawful_seeClean {F : Type} (ctx : List Atom)
    (f : (real : Type) → [SailReal real] → [SailReal.Laws real] → F → Prog)
    (real : Type) [SailReal real] (x : F) {cs : List CallKind}
    (hC : ((Case.ofLawful ctx f Prog.done).prog real x).Calls cs)
    (hLaw : [SailReal.Laws real] → (f real x).Calls cs → ProgSeeClean (f real x)) :
    ProgSeeClean ((Case.ofLawful ctx f Prog.done).prog real x) := by
  unfold Case.ofLawful at hC ⊢
  dsimp only at hC ⊢
  by_cases h : SailReal.Laws real
  · simp only [h, ↓reduceDIte] at hC ⊢
    exact @hLaw h hC
  · simp only [h, ↓reduceDIte]
    exact .done

private theorem sc_FcvtzsVector :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      toFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_FcvtzuVector :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      toFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_FcvtzsScalar :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      toFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_FcvtzuScalar :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      toFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_ScvtfVector :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      fromFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_UcvtfVector :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      fromFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_ScvtfScalar :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      fromFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

private theorem sc_UcvtfScalar :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs ProgSeeClean := by
  intro c hc real _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.body at hC ⊢
    exact ofLawful_seeClean _ _ real x hC fun hC' =>
      fromFixed_converted_seeClean real _ _ _ _ _ _ _ _ hq hC'

public section

/-- **All 18 SEE-raising forms in `fullData` are `ProgSeeClean`** (D989). -/
theorem fullData_raisers_seeClean (f : Form) (d : FormData f)
    (hR : f ∈ seeRaiserForms18) (hd : fullData f = some d) :
    d.AllProgs ProgSeeClean := by
  simp only [seeRaiserForms18, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · cases hd; exact sc_Autia
  · cases hd; exact sc_Autib
  · cases hd; exact sc_Hint
  · cases hd; exact sc_FcvtzsVector
  · cases hd; exact sc_FcvtzuVector
  · cases hd; exact sc_FcvtzsScalar
  · cases hd; exact sc_FcvtzuScalar
  · cases hd; exact sc_MsrImmediate
  · cases hd; exact sc_PaciaHint
  · cases hd; exact sc_PacibHint
  · cases hd; exact sc_Rshrn
  · cases hd; exact sc_ScvtfVector
  · cases hd; exact sc_UcvtfVector
  · cases hd; exact sc_ScvtfScalar
  · cases hd; exact sc_UcvtfScalar
  · cases hd; exact sc_SqrshrnVector
  · cases hd; exact sc_UqrshrnVector
  · cases hd; exact sc_SqrshrunVector

end

end IsaWitness.Forms.Table.SeeCleanRaisers
