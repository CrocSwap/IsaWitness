/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeProof
public import IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryMsrF
public import IsaWitness.Std.Cycle.Proof.S3SeeRetrySimdF
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryHintF
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryPacF
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Inventory.Defs

/-!
# (d-see) `PartSeeRetryV2`, proved (decisions 234, 236, 241, 246)

`s3_partSeeRetryV2`: from `S3Hyp`, the retry amendment `WitnessedRetry`, and the two named residuals that the V1
retry also uses (`ModelCallsNoSee`, decisions 134/139; `CensusSlow`, decision 213), every SEE raise of a classified
word resolves by arm (a), (b) or (c).

The raising form is one of the 14 forms of the raiser census (`S3SeeRaiserCensus.noSee_fullInventory`; any other form
is `NoSee`). Per form:
- `HINT`: arm (a) (`SeeRetryHintF.case_Hint`);
- `MSR (immediate)`: arm (a) for `XAFLAG`, arm (b) otherwise (`SeeRetryMsrF.case_MsrImmediate`);
- the six AdvSIMD narrow-shift and fixed-point conversion raisers: arm (b) (`SeeRetrySimdF`); the two `SCVTF`/`UCVTF`
  vector forms never raise (their fields exclude the cube);
- `PACIA`/`PACIB (hint)`: vacuous, since their only SEE word is classified as `HINT` (`SeeRetryPacF`);
- `AUTIA`/`AUTIB (hint)`: arm (c) (`SeeRetryPacF.case_Autia`, `case_Autib`).

The context (`RetryCtx`): readiness at the pre-decode state from `s3_partReadyExec`; `PrimNoSee` from
`ModelCallsNoSee`; draw safety from `CensusSlow`; the canonical inventory from `S3Hyp.invCanon`; and the witnessed
retry target from `WitnessedRetry` at the fetched word (`fetchInstr_ok_facts`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryCertF IsaWitness.Std.Cycle.Proof.CallNoSee

namespace IsaWitness.Std.Cycle.Proof.SeeRetryV2F
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

private theorem canon_eq {f : Form} {W W' : FormWitness f} (h : fullInventory f = some W)
    (h' : fullInventory f = some W') : W' = W :=
  Option.some.inj (h'.symm.trans h)

/-- The shared premises of the per-form cases, at the raising form's SEE index. -/
private theorem retryCtx (real : Type) [SailReal real] [SailReal.Laws real] (hM : ModelCallsNoSee)
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) (hWR : WitnessedRetry inv s c acc) {sF sX : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {d0 : DecodedForm inv} (hReach : ReachExec s sF sX drawn w)
    (hcl : classify inv w = some d0) : RetryCtx real inv sX d0.form.seeIndex w d0.form := by
  obtain ⟨hU, -, hE, hMem⟩ := s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl
  refine ⟨hU, hE, hMem, primNoSee_of hM, H.invCanon, ?_⟩
  intro f hf
  obtain ⟨s4, hR, hfetch, -⟩ := hReach
  obtain ⟨w', hr, -, -, alt, halt, pa, a, g, p, hout, hword⟩ :=
    fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hR _ sF hfetch
  have hw' : w = w' := (Prod.mk.inj hr).2
  subst hw'
  exact hWR alt halt pa a g p hout d0.form f (by rw [← hword]; exact classifyForm_of_classify hcl)
    (by rw [← hword]; exact hf)

public section

/-- **(d-see) SEE retry resolution, V2** (decisions 234, 236, 241), given the residuals `ModelCallsNoSee` and
no census residual (`drawsSafe_fullInventory_free`, LAND-CLOSE). -/
theorem s3_partSeeRetryV2_free (hM : ModelCallsNoSee) : PartSeeRetryV2 := by
  unfold PartSeeRetryV2
  intro real _ _ inv s c acc H hWR sF sX drawn w d0 hReach hcl c0 hc0 _hctx e s1 hrun hsee
  have C := retryCtx real hM H hWR hReach hcl
  have hw := s7_classify_sound inv w d0 hcl
  have hcf := classifyForm_of_classify hcl
  have hDS := S3PartTakenCensusV2.drawsSafe_fullInventory_free d0.form d0.witness (H.invCanon _ _ d0.inInv) real c0 hc0
    d0.fields
  show RetryOutcome real inv w s1
  obtain ⟨f, W, hinv, x⟩ := d0
  simp only at C hw hcf hDS hc0 hrun
  have hmem : f ∈ S3SeeRaiserCensus.seeRaiserForms := Classical.byContradiction fun hn => by
    have := noSee_of_notRaiser real C hn sX W hinv c0 hc0 x e s1 hrun
    rw [hsee] at this
    cases this
  simp only [S3SeeRaiserCensus.seeRaiserForms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.Autia.form = some Forms.System.Autia.witness)
    exact SeeRetryPacF.case_Autia real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.Autib.form = some Forms.System.Autib.witness)
    exact SeeRetryPacF.case_Autib real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.Hint.form = some Forms.System.Hint.witness)
    exact SeeRetryHintF.case_Hint real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form = some Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness)
    exact SeeRetrySimdF.case_FcvtzsVector real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.form = some Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness)
    exact SeeRetrySimdF.case_FcvtzuVector real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.MsrImmediate.form = some Forms.System.MsrImmediate.fullWitness)
    exact SeeRetryMsrF.case_MsrImmediate real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.PaciaHint.form = some Forms.System.PaciaHint.witness)
    exact SeeRetryPacF.case_PaciaHint real C hcf hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.System.PacibHint.form = some Forms.System.PacibHint.witness)
    exact SeeRetryPacF.case_PacibHint real C hcf hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.VectorArithmetic.Rshrn.form = some Forms.VectorArithmetic.Rshrn.witness)
    exact SeeRetrySimdF.case_Rshrn real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.form = some Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness)
    exact (SeeRetrySimdF.case_ScvtfVector real C.prim hc0 x hDS hrun hsee).elim
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.form = some Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness)
    exact (SeeRetrySimdF.case_UcvtfVector real C.prim hc0 x hDS hrun hsee).elim
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.VectorArithmetic.SqrshrnVector.form = some Forms.VectorArithmetic.SqrshrnVector.witness)
    exact SeeRetrySimdF.case_SqrshrnVector real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.VectorArithmetic.UqrshrnVector.form = some Forms.VectorArithmetic.UqrshrnVector.witness)
    exact SeeRetrySimdF.case_UqrshrnVector real C hc0 x hw hDS hrun hsee
  · obtain rfl := canon_eq (H.invCanon _ W hinv) (rfl : fullInventory Forms.VectorArithmetic.SqrshrunVector.form = some Forms.VectorArithmetic.SqrshrunVector.witness)
    exact SeeRetrySimdF.case_SqrshrunVector real C hc0 x hw hDS hrun hsee

end

/-- **(d-see) SEE retry resolution, V2, with no residual**: `ModelCallsNoSee` is proved (decision 235) and draw safety
needs no census (LAND-CLOSE). -/
public theorem s3_partSeeRetryV2_proved : PartSeeRetryV2 := s3_partSeeRetryV2_free CallNoSee.modelCallsNoSee

#print axioms s3_partSeeRetryV2_proved

end IsaWitness.Std.Cycle.Proof.SeeRetryV2F
