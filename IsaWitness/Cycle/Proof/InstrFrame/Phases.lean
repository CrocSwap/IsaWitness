/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.Cycle.Proof.S3V2.Top
public import IsaWitness.Cycle.Proof.S7DecodeAgrees
public import IsaWitness.Cycle.Proof.SveV1.C.Body
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
/-!
# The phases of an S3 `.instr` cycle (M1a P5-1, Doug D1746)

From S3's hypotheses at `s` and the `.instr` witness of a cycle `__TopLevel s = .ok () t`:
`__DecodeExecute` at the pre-decode state `sX` is the executing case program at `sExec` (directly,
or after the SEE retry), and the cycle then ends with `PMUEvent INST_RETIRED` and `userEnd`
(normal arm) or `userEnd` alone (exception-taken arm, `sMid` at EL0). The facts are S3's own:
`S3V2Top.Facts.s3_partReadyExec` / `s3_partSeeRetryV2_proved` (readiness, retry),
`formRun_scoped_closed` (`ExecW sX sMid`), `S3V2Top.Leaves.retire_of_ready` /
`earlyEndDone_of_execW` (the end runs), and `SveV1.reachTopEq` (the top-level equation); the final
state is pinned by determinism.
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- The step theorem at a SEE-retry target (`classifyAbove`), as `s7_classify_decode_agrees`. -/
theorem above_decode_agrees {see : Int} (h : classifyAbove inv see w = some d)
    (hc : cs ∈ d.witness.spec.cases) (pc : Int) (u : State) (hready : UserReady d.form u)
    (hctx : cs.ctx.Holds u.regs) :
    (__DecodeA64 (real := real) pc w : SailM Unit) u = (cs.prog real d.fields).run u := by
  have hw := classifyAbove_sound inv see w d h
  subst hw
  have hstep := d.witness.step
  unfold FormSpec.Step at hstep
  split at hstep
  · exact hstep cs hc real d.fields pc u hready hctx
  · exact hstep cs hc real d.fields pc u hready hctx

/-- The registers the cycle end writes after the program: `PMUEvent` (`CycleAmbient`) and
`userEnd` (`userEndFp`). -/
def endFp : Footprint := CycleAmbient ++ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp

section Retire
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_trans agree_of_restore)

/-- From a state ready for retirement, `PMUEvent INST_RETIRED` then `userEnd` keep every location
outside `endFp`. -/
theorem retire_agree {sR sP t : State} (hSR : StepReady sR) (hNS : NonSecureCycle sR.regs)
    (hel0 : sR.regs.PSTATE.EL = 0#2)
    (hP : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP)
    (hU : userEnd sP = .ok () t) :
    ∀ l : Loc, (∀ x ∈ endFp, x.overlaps l = false) → Agree [l] sR.regs t.regs := by
  obtain ⟨sP', hrunP, -, -, -, -, hregs⟩ :=
    hPmu.pmu_quiet sR hSR.off hSR.user PMU_EVENT_INST_RETIRED
  have e : sP' = sP := (EStateM.Result.ok.inj (hrunP.symm.trans hP)).2
  subst e
  have fSPE : Register.SPESampleInFlight.get sP'.regs = Register.SPESampleInFlight.get sR.regs := by
    have := congrArg Register.SPESampleInFlight.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fFeat : sP'.regs.FeatureImpl = sR.regs.FeatureImpl := by
    have := congrArg Regs.FeatureImpl hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fSCR : sP'.regs.bank_BitVec_64 .SCR_EL3 = sR.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .SCR_EL3
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have fMDSCR : sP'.regs.bank_BitVec_64 .MDSCR_EL1 = sR.regs.bank_BitVec_64 .MDSCR_EL1 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .MDSCR_EL1
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have fPS : sP'.regs.PSTATE = sR.regs.PSTATE := by
    have := congrArg Regs.PSTATE hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have hel0P : sP'.regs.PSTATE.EL = 0#2 := by rw [fPS]; exact hel0
  intro l hl
  have h1 : Agree [l] sR.regs sP'.regs :=
    agree_of_restore hregs (fun x hx => hl x (List.mem_append_left _ hx))
  refine agree_trans h1 (hUE.userEnd_agree sP' t (by rw [fSPE]; exact hSR.off.speIdle)
    (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) hU l (fun x hx => hl x (List.mem_append_right _ hx)))
  · unfold featureAt; rw [fFeat]; exact hNS.1
  · unfold haveEL featureAt; rw [fFeat]; exact hNS.2.1
  · show _get_SCR_EL3_Type_NS (sP'.regs.bank_BitVec_64 .SCR_EL3) = 1#1
    rw [fSCR]; exact hNS.2.2
  · unfold noAArch32Above featureAt; rw [fFeat]; exact hSR.user.noAArch32Above
  · unfold featureAt; rw [fFeat]; exact hSR.user.aa64el0
  · rw [hel0P]; exact fun h => absurd h (by decide)
  · show _get_MDSCR_EL1_Type_SS (sP'.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
    rw [fMDSCR]; exact hSR.off.mdscr.1

end Retire

section S3
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [hL : IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32}

/-- `__DecodeExecute` at `sX` is the executing case program at `sExec`, when that program raises
no SEE exception. -/
theorem decodeExecute_eq_prog (H : S3HypFullG canon inv s c acc)
    (hWR : WitnessedRetry inv s c acc) (hreach : ReachExec s sF sX drawn w)
    (hform : ExecForm real inv w sX sExec d cs)
    (hnoSEE : ∀ e t', (cs.prog real d.fields).run sExec = .error (.User e) t' → IsSEE e = false) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      (cs.prog real d.fields).run sExec := by
  obtain ⟨hc, hctx, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, hctx0, hrun0, hsee, habove, _⟩⟩ := hform
  · obtain ⟨hU, hHalt, -, -⟩ := hF.s3_partReadyExec inv s c acc H sF sExec drawn w d hreach hcl
    have hag := s7_classify_decode_agrees inv w d hcl cs hc real
      (BitVec.toNat sExec.regs._PC) sExec hU hctx
    rw [decodeExecute_eq w sExec hHalt (fun e t h => hnoSEE e t (hag ▸ h)), hag]
  · obtain ⟨hU0, hHalt0, -, -⟩ := hF.s3_partReadyExec inv s c acc H sF sX drawn w d0 hreach hcl0
    have hag0 := s7_classify_decode_agrees inv w d0 hcl0 c0 hc0 real
      (BitVec.toNat sX.regs._PC) sX hU0 hctx0
    have hfirst := hag0.trans hrun0
    rcases hF.s3_partSeeRetryV2_proved real inv s c acc H hWR sF sX drawn w d0 hreach hcl0 c0 hc0
        hctx0 e sExec hrun0 hsee with
      ⟨d', cs', habove', -, -, hU', hHalt1, -⟩ | ⟨hnone, -⟩ | ⟨-, hnone, -⟩
    · have hd : d' = d := Option.some.inj (habove'.symm.trans habove)
      subst hd
      rw [decodeExecute_retry_eq real w sX sExec e hHalt0 hfirst hsee hHalt1]
      exact above_decode_agrees habove hc _ sExec hU' hctx
    · rw [habove] at hnone; cases hnone
    · rw [habove] at hnone; cases hnone

variable [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

/-- **Normal arm.** The program ends at `sMid`; the cycle ends with `PMUEvent INST_RETIRED` from
`sMid` and `userEnd` to `t`. -/
theorem instrOk_phases (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State} (hmid : (cs.prog real d.fields).run sExec = .ok () sMid) :
    ExecW sX sMid ∧ ∃ sP, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sMid = .ok () sP ∧
      userEnd sP = .ok () t := by
  have hde : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () sMid := by
    rw [decodeExecute_eq_prog H hWR hreach hform (fun e t' h => by rw [hmid] at h; cases h), hmid]
  have hRO := formRun_scoped_closed (canon := canon) real inv s c acc H hcs sF sX sExec drawn w
    d cs hreach hform (hRS sF sX sExec drawn w d cs hreach hform)
  rw [hmid] at hRO
  refine ⟨hRO, ?_⟩
  obtain ⟨⟨hSR, hNS⟩, ⟨-, hA64⟩, -, hIT, -, -⟩ := hRO
  obtain ⟨sP, t', hP, hU, -⟩ := hL.retire_of_ready sMid hSR hNS hSR.user.el0 hA64 hIT
  have hP' : SveV1.retireEvent sMid = .ok () sP := hP
  have htop := SveV1.reachTopEq (real := real) hreach H.ready.cfg.debugOff
  rw [htop] at hrun
  simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, hde, hP',
    hU] at hrun
  cases hrun
  exact ⟨sP, hP, hU⟩

/-- **Exception-taken arm.** The program takes an exception to `sMid` at EL0; the cycle ends with
`userEnd` from `sMid` to `t`. -/
theorem instrTaken_phases (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State}
    (hmid : (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid)
    (hel : sMid.regs.PSTATE.EL = 0#2) :
    ExecW sX sMid ∧ userEnd sMid = .ok () t := by
  have hde : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) sMid := by
    rw [decodeExecute_eq_prog H hWR hreach hform (fun e t' h => by
      rw [hmid] at h; cases h; simp [IsSEE]), hmid]
  have hRO := formRun_scoped_closed (canon := canon) real inv s c acc H hcs sF sX sExec drawn w
    d cs hreach hform (hRS sF sX sExec drawn w d cs hreach hform)
  rw [hmid] at hRO
  have hW : ExecW sX sMid := by
    obtain ⟨-, hE⟩ := hRO
    simp only [IsExceptionTaken, ite_true] at hE
    exact hE hel
  refine ⟨hW, ?_⟩
  obtain ⟨-, t', hU, -⟩ := hL.earlyEndDone_of_execW hW
  have htop := SveV1.reachTopEq (real := real) hreach H.ready.cfg.debugOff
  have hres : EStateM.Backtrackable.restore sMid (EStateM.Backtrackable.save sX) = sMid := rfl
  rw [htop] at hrun
  simp only [bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, hde, hres,
    execHandler_taken, hU] at hrun
  cases hrun
  exact hU

section End
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_trans agree_of_restore)

/-- **The end frame of an `.instr` cycle (normal arm)** (sve-byte's B1): every location outside
`endFp` has the same value at `t` as after the program (`sMid`). -/
theorem endAgree (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State} (hmid : (cs.prog real d.fields).run sExec = .ok () sMid) :
    ∀ l : Loc, (∀ x ∈ endFp, x.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  obtain ⟨hW, sP, hP, hU⟩ := instrOk_phases H hcs hWR hRS hrun hreach hform hmid
  obtain ⟨⟨hSR, hNS⟩, -, -, -, -, -⟩ := hW
  exact retire_agree hSR hNS hSR.user.el0 hP hU

omit hPmu lr in
/-- **The end frame (exception-taken arm)**: every location outside `userEndFp`. -/
theorem endAgree_taken (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State}
    (hmid : (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid)
    (hel : sMid.regs.PSTATE.EL = 0#2) :
    ∀ l : Loc, (∀ x ∈ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp, x.overlaps l = false) →
      Agree [l] sMid.regs t.regs := by
  obtain ⟨hW, hU⟩ := instrTaken_phases H hcs hWR hRS hrun hreach hform hmid hel
  obtain ⟨⟨hSR, hNS⟩, -, -, -, -, -⟩ := hW
  intro l hl
  refine hUE.userEnd_agree sMid t hSR.off.speIdle (fun _ => ⟨hNS.1, hNS.2.1, hNS.2.2,
    hSR.user.noAArch32Above, hSR.user.aa64el0, fun h => absurd (hel ▸ h) (by decide),
    hSR.off.mdscr.1⟩) hU l hl

end End

end S3

end IsaWitness.Std.Cycle.InstrFrame
