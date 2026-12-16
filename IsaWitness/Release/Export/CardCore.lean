/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.L6CycleParts
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.CardProgress
public import IsaWitness.Release.Export.CardNoRetry
import IsaWitness.Release.S3V2Wiring
/-!
# IsaWitness.Release.Export.CardCore

D2 core (progress at one card pc). The S3 bundle holds at the cycle start `u = seeReset s`, and
no interrupt is pending (`QuietPend`). The fetched word is pinned to `w0`, which is a non-SEE-raiser
whose reached forms run normally (`FormRunOkAt`). Then a user cycle exists.

Route:
- D2b: the cycle's own draw is not taken.
- `s3_body_of_notTaken_proved` (l6-prove): the run is `.ok` and the outcome either ends at EL0 or
  is a synchronous entry or a no-target retry, each with its run evidence.
- The synchronous entries are refuted by the evidence. A fetch entry needs the fetch to fail after
  the prefix (refuted by `hfetch`). A taken or undefined entry needs the form run to fail (refuted
  by `FormRunOkAt`).
- The retry is refuted by D2d.
- EL0 gives `UserCycle` (CardCycle).
-/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.Export.CardCore
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.L6Retry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- **D2 core.** -/
theorem progress_core [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv (seeReset s) c acc) (hCfg : CfgScope (seeReset s))
    (wr : WitnessedRetry inv (seeReset s) c acc)
    (hS : S3RunScope real @LandScopeQ357S inv (seeReset s))
    (hq : QuietPend (seeReset s).regs)
    (w0 : BitVec 32)
    (hw0 : ∀ sF sX drawn w, ReachExec (seeReset s) sF sX drawn w → w = w0)
    (hok : FormRunOkAt real inv (seeReset s) w0)
    (hnr : NonRaiserWord w0 = true)
    (hinv : ∀ f W, inv f = some W → fullInventory f = some W)
    (hfetch : ∀ s4 drawn, ReachFetch (seeReset s) s4 drawn →
      ∃ r sF, (__FetchInstr (seeReset s).regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .ok r sF) :
    ∃ t, UserCycle real inv s t := by
  have r := H.ready
  have user : Debug.UserCtx (seeReset s) :=
    ⟨r.el0, r.aarch64, r.noAArch32Above, r.securityEncoding, r.aa64el0, r.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) hq
  obtain ⟨t, hrun, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved real inv (seeReset s) c acc H hCfg wr hS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 real inv (seeReset s) t :=
    not_noTargetRetry hinv (fun sF sX drawn w f reach hf =>
      nonRaiser_of_word hnr f (hw0 sF sX drawn w reach ▸ hf))
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, _, hok4⟩ := hfetch s4 drawn hreach
        rw [hok4] at hseg; cases hseg
      | taken _ sF sX sExec _ drawn w d cs hexec hform hrun' _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
      | undefined sF sX sExec _ drawn w d cs _ hexec hform hrun' _ _ _ =>
        have := hw0 sF sX drawn w hexec; subst this
        obtain ⟨_, hok', _⟩ := hok sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
    · exact absurd hr hnoRetry
  have hout' : CycleOutcome real inv (seeReset s) t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  exact ⟨t, userCycle_of_el0 hrun hout' hel⟩

end IsaWitness.Release.Export.CardCore
end
