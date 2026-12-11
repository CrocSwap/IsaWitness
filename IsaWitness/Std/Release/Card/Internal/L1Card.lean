/-
SPDX-License-Identifier: Apache-2.0
-/
module
import IsaWitness.Std.Arch.Choice.Internal.Kept
import IsaWitness.Std.Arch.Census.EffectiveTCF
import IsaWitness.Std.Arch.Choice.Internal.DeadDrawDet
import IsaWitness.Std.Arch.Debug.Internal.Off.Brbe
import IsaWitness.Std.Arch.Debug.Internal.Off.Catch
import IsaWitness.Std.Arch.Debug.Internal.Off.Pmu
import IsaWitness.Std.Arch.Debug.Internal.Off.Profile
import IsaWitness.Std.Arch.Debug.Internal.Off.SpePost
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.AbortTarget
import IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns
import IsaWitness.Std.Arch.Exception.Internal.Drive
import IsaWitness.Std.Arch.Exception.Ec
import IsaWitness.Std.Arch.Exception.Eret
import IsaWitness.Std.Arch.Exception.Internal.EretObserved
import IsaWitness.Std.Arch.Exception.Internal.Irq
import IsaWitness.Std.Arch.Exception.Internal.IntHook
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.Std.Arch.Exception.Internal.Post5Split
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Forms.Cssc.Abs
import IsaWitness.Std.Model.Closure.K
import IsaWitness.Std.Kit.Core.ObservationFrame
import IsaWitness.Std.Arch.L1.Status
import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
import IsaWitness.Std.Arch.Memory.Internal.ExclusivePayload
import IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import IsaWitness.Std.Arch.Memory.Internal.L1
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Readiness.Discharge
import IsaWitness.Std.Arch.Translate.Internal.PropsAddr
import IsaWitness.Std.Arch.Translate.Internal.PropsUpd
import IsaWitness.Std.UserView.Cycle.Internal.CycleBttAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import IsaWitness.Std.UserView.Cycle.Internal.CycleProof
import IsaWitness.Std.UserView.Cycle.Internal.CycleUsable
import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import IsaWitness.Std.UserView.Cycle.Internal.CycleSErrorComplete
import IsaWitness.Std.UserView.Decode.Memory.Internal.ReleaseBttCatalogue
import IsaWitness.Std.UserView.Decode.Memory.Internal.ReleaseDecodeNoME
import IsaWitness.Std.UserView.Frame.Internal.BttCycle
import IsaWitness.Std.UserView.Fetch.Internal.Fetch
import IsaWitness.Std.UserView.Projection.Internal.ModelFindings
import IsaWitness.Std.UserView.Projection.Internal.ProjectionAgreement
import IsaWitness.Std.UserView.UserView.ReleaseProjection
import IsaWitness.Std.Release.Setup.Internal.ReleaseSelectedCycle
import IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import IsaWitness.Std.Arch.Fetch.V22

public section

namespace IsaWitness.Std.L1

/-- A kernel-checked producer for one obligation in the generated inventory. -/
structure Evidence where
  claim : Prop
  proof : claim

/-- The inventory key identifies the obligation even while its proof is open. -/
structure Obligation where
  key : String
  evidence : Option Evidence

/-- The ten L1 completion items. A field records the evidence and open obligations
for that item without making a completion claim about other fields. -/
structure Card where
  forms : List Obligation
  kit : List Obligation
  cycle : List Obligation
  memory : List Obligation
  translation : List Obligation
  exception : List Obligation
  choice : List Obligation
  debug : List Obligation
  userView : List Obligation
  shadows : List Obligation

/-- Attach a theorem without erasing its proposition from the card. -/
private def proved (key : String) {claim : Prop} (proof : claim) : Obligation :=
  ⟨key, some ⟨claim, proof⟩⟩

/-- Record a remaining obligation by its stable inventory key. -/
private def pending (key : String) : Obligation :=
  ⟨key, none⟩

open IsaWitness.Std

/-- Use the compiled call-class evidence for the obligation that it covers. -/
private def callReceipt (key : String) (cls : CallClass) : Obligation :=
  match cls.l1 with
  | .proved _ proof => proved key proof
  | .pending | .noContent | .finding => pending key

/-- The release requires compiled, per-form no-model-error proofs for tiers A, B and C. -/
def releaseDecodeNoMEKey : String := "A/B/C per-form decode-execute no-model-error proof"

/-- Stable obligation key for the complete release exception-entry evidence. -/
def completeExceptionEntryNoMEKey : String := "exclude internal model error on complete exception entry"

/-- Approved release premises for RAM read backing and the GB10 SCR_EL3.GCSEn field. -/
def releasePremiseKeys : List String := ["release-ram-read-backing", "gb10-scr-gcsen-res0"]

/-- Existing L1 proof producers and outstanding cross-form obligations.
The generated table also reads the per-form, projection, census and shadow ledgers. -/
def current : Card where
  forms := [
    proved "ABS per-form decode-execute equation" Forms.Cssc.Abs.step,
    proved "ST64BV0 per-form decode-execute equation" Forms.LoadStore.St64bv0.step,
    proved releaseDecodeNoMEKey (@UserView.Decode.releaseDecodeNoMEEvidence),
    proved "per-form decode-execute keeps Branchtypetaken != RESET at EL0 (hDec of bttPreserved_at)"
      (@UserView.Decode.releaseBranchEvidence)
  ]
  kit := [
    proved "canonical closure kernel" (@Kit.Closure.K.sailTryCatchG),
    proved "canonical projection frame" (@Kit.Core.ObservationFrame.bind_preserves Unit Unit Unit Unit Unit),
    proved "Pilot-generated system-register interface" Exception.Drive.spsrset_spec,
    proved "generated whole-cycle choice-state closure" (@Choice.Kept.topLevel_cs)
  ]
  cycle := [
    proved "cycle split and interrupt check" UserView.cycleSplit,
    proved "fetch, decode and execute sequencing" UserView.userStep,
    proved "A64 decode and execute bridge" UserView.decodeExecuteA64,
    proved "fetch agrees with user-view bytes under FetchScope" UserView.fetchProducer,
    proved "user-body assembly under Debug.Off" (@UserView.topLevel_userBody),
    proved "conditional user-body Branchtypetaken assembly" (@UserView.userBody_btt),
    proved "cycle-wide Branchtypetaken preservation" (@UserView.Btt.bttPreserved_at),
    proved "pending interrupt hook to modeled IRQ, FIQ and SError entry" Exception.interruptHook,
    proved "cycle-wide model-error exclusion" (@UserView.cycle_noModelError)
  ]
  memory := [
    proved "single-load effects" Mem.Store.singleLoad_holds,
    proved "scoped single-store effects" Mem.Store.storeSingle_holds,
    callReceipt "plain and ordered memory calls, plans and locality" .memory,
    proved "store locality under named premises" Mem.Store.storeLocality'_holds,
    proved "aligned LSE atomic calls including unsuccessful compares" Mem.atomicCallPlan_holds,
    proved "exclusive monitor set and pass calls" Mem.exclusiveMonitorCalls_holds,
    proved "aligned GPR read payloads including exclusive loads" (@Mem.Store.alignedGprReadCall),
    proved "aligned GPR write payloads including successful exclusive stores" (@Mem.Store.alignedGprWriteCall),
    pending "post-release: base MTE LDG and STG tag data effects",
    pending "post-release: MTE2 allocation-tag access and tag-array effects",
    pending "post-release: read-check-write atomic data effects when THE is enabled",
    pending "post-release: guarded control stack record data effects when GCS is enabled",
    pending "post-release: 64-byte memory data and status effects when LS64 is enabled",
    pending "post-release: highest-address-first pairs when LRCPC3 is enabled",
    pending "post-release: MMIO data memory effects",
    pending "post-release: data memory faults and abort effects",
    pending "post-release: big-endian data memory effects"
  ]
  translation := [
    proved "TLB-off Sail correspondence with named feature premises" Translate.Proof.translateEquiv,
    proved "translation read set locality" Translate.readSetLocal,
    proved "translation read set bound" Translate.readsBounded,
    proved "translation updates only flags" Translate.updateIsFlags,
    proved "translation result permission" Translate.okPermits,
    proved "translation fault has no update" Translate.faultNoUpdate,
    proved "translation alternative is unique" Translate.singleAlt,
    proved "missing leaf gives a walk fault" Translate.noLeafIsWalkFault,
    proved "translation update idempotence" Translate.updateIdempotent,
    proved "translation keeps offset" Translate.offsetKept,
    proved "translation page uniformity" Translate.pageUniform,
    proved "translation ignores VA top byte when TBI applies" Translate.tagInsensitive
  ]
  exception := [
    callReceipt "TakeException architectural receipt including IESB" .exceptionEntry,
    proved "TakeException footprint restoration" Exception.Iesb.entry_footprintRestore,
    proved "synchronous abort handoff" (@Exception.abort_handoff),
    proved "translation produces the routed abort fault fields" (@Exception.translationFaultShape_of_translateAddress),
    proved "faulting instruction fetch hands its actual fault to routed exception entry" (@UserView.fetch_abort_handoff),
    proved "abort syndrome helper returns normally" (@Exception.abortSyndrome_runs),
    proved "IRQ entry" Exception.irqEntryV2,
    proved "ERET body" Exception.eretBodyV2,
    proved "ERET observed architectural receipt including IESB" Exception.Iesb.exceptionReturn_observed,
    proved "exception class decode" Exception.exceptionClassLowerV2,
    proved "UNDEFINED hand-off at the routed level (EL2 only under EL2Enabled)" (@Exception.undefEntry),
    proved "abort hand-off at the routed level (EL2 only under EL2Enabled)" (@Exception.abort_handoff_target),
    proved completeExceptionEntryNoMEKey (@UserView.cycleExceptionEntryNoME),
    proved "no step throws an SError (NoSErrorStep, hypothesis of cycle_noModelError)" (@UserView.cycle_noSError_of_latched_decoder)
  ]
  choice := [
    proved "dead draw from lockstep" (@DeadDraw.obs_of_detH Unit),
    proved "top-level choiceState frame" (@Choice.Kept.topLevel_keeps_choiceState),
    proved "typed census readiness across the decode latch" (@CensusReady.setSEE),
    proved "PAC translation-size readiness across the decode latch" (@pacTxSZ_setSEE),
    proved "LDXP ModelDefect.ldxpOverlap128 scoped exclusion (128-bit, equal destinations, UNKNOWN only)"
      (@UserView.ldxpOverlap128_scopedExclusion),
    proved "LDAXP ModelDefect.ldxpOverlap128 scoped exclusion (128-bit, equal destinations, UNKNOWN only)"
      (@UserView.ldaxpOverlap128_scopedExclusion),
    proved "FSQRT exact-rational model finding (sqrt_real raises RealInexact on 2.0)"
      UserView.fsqrt_two_realInexact,
    proved "effective tag-check mode query for ready EL0 execution" Census.effectiveTCF_runs
  ]
  debug := [
    proved "debug catch off frame" Debug.Off.catchOff,
    proved "profiling off frame" Debug.Off.profileOff,
    proved "SPE hooks off frame" Debug.Off.speHooks_off,
    proved "BRBE quiet under Debug.Off" (@Debug.Off.brbe_quiet),
    proved "PMU event quiet under Debug.Off" (@Debug.Off.pmu_quiet),
    proved "halted register view under Debug.Off" (@UserView.haltedAt_of_off),
    proved "complete per-cycle off-frame coverage" (@UserView.releaseSelectedCycle)
  ]
  userView := [
    proved "canonical UserView of extended projection" (@UserView.projX_toUserView),
    proved "projected result relation lifted to Sail decode-execute" (@UserView.witness_projStep),
    proved "read inclusion and write overlap for sequential projections" (@UserView.witness_v1ProjStep),
    proved "projected per-form effect completeness" (@UserView.releaseProjectedEffects),
    proved "ST64BV0 projection residual (ACCDATA_EL1 outside the v1 read class)"
      UserView.st64bv0_accdataOutsideReadClass
  ]
  shadows := [
    proved "exact shadow tail correspondence" (@Exception.post5_eqr),
    proved "IsaWitness.Std.UserView.cycleDraws_pending_classes" UserView.cycleDraws_pending_classes,
    proved "IsaWitness.Std.UserView.svcFetchRun_eq" UserView.svcFetchRun_eq,
    proved "IsaWitness.Std.UserView.topLevel_of_cycleA64Word" (@UserView.topLevel_of_cycleA64Word),
    proved "IsaWitness.Std.UserView.userPrefix_eq_core" UserView.userPrefix_eq_core,
    proved "IsaWitness.Std.UserView.userEnd_eq_core" UserView.userEnd_eq_core
  ]

end IsaWitness.Std.L1

