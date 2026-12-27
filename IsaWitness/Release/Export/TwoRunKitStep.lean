/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleChoice
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleDecRet
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleInstr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubEnd
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.Release.Export.TwoRunCycleLdpX
public import IsaWitness.Release.Export.TwoRunCycleTop
public import IsaWitness.Release.Export.TwoRunCycleTopNS
public import IsaWitness.Release.Export.TwoRunStepPairRDefs
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Release.Export.TwoRunCycleTopNSR
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
public import IsaWitness.Release.Export.KitLdpPostFacts
public import IsaWitness.Release.Export.SvebRegFormDefsFacts
public import IsaWitness.Release.Export.KitL1CondDefs
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Tools.Export.InstructionFacts.STwoRun
public import IsaWitness.Chip.Export.InstructionFacts.GB10.MemModel
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.Common.Data0
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Interface.STwoRunE
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.FormsStepDataProcImm
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle
public import IsaWitness.Release.Export.GicPendingMono
public import IsaWitness.Release.Export.InstructionData.TwoRun.LoadInputs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.RetOff
public import IsaWitness.Release.Export.KeyedSys
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLoadR
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLoadUGprFacts
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUMemDefs
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SeeResetViewFacts
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebCycleFrame
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCardFrameSame
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunCycleFetchPairHDE
public import IsaWitness.Release.Export.TwoRunCycleLdpXH
public import IsaWitness.Release.Export.TwoRunDitEnvelope
public import IsaWitness.Release.Export.TwoRunDitFrame
public import IsaWitness.Release.Export.TwoRunLdpDecodeOk
public import IsaWitness.Release.Export.TwoRunLdpReadOk
public import IsaWitness.Release.Export.TwoRunLeafUpdateView
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunRetWordP
public import IsaWitness.Release.Export.TwoRunSeeReset
public import IsaWitness.Release.Export.TwoRunSimdBank
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunWalkPairOff
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf

/-!
# `Release.Export.KitTwoRunStep`: generic two-run step lifters

Card-interface-clean generic two-run machinery lifting single-run Sail execution and
`FormValid` effect programs (`Prog`) into `SPairM` / `StepPair` / `LockstepCert`:

1. `Prog.single_frame_of_writes`: single-run structural induction on `p : Prog` proving that
   any call-free, choice-free program with `p.Writes ws` and `p.FramesOK` preserves `mem`,
   `events`, `choiceState`, and every register location disjoint from `ws`.
2. `decodeExecute_spair_of_singleRun` & `decodeA64_spair_of_singleRun`: universal bridges
   from any single-run execution equality to `SPairM` / `SPairAt`.
3. `decodeA64_spair_of_formValid`: lifts any `FormValid` case-program pairing to `__DecodeA64`.
4. `sameObs_of_events_eq`, `sameObs_of_events_push`, `sameObs_eraseValue_memWrite`:
   observation equality helpers for pure-reg/branch/sys, public-address loads, and value-erased stores.
5. `lockstepCert_of_topLevel_nsRE`: single-step `LockstepCert` constructor from
   the lemmas on pairs of whole steps.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitTwoRunStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Forms
open IsaWitness.Release.TwoRun
set_option autoImplicit false

/-! ## 1. `skipSites` frame lemmas -/

/-! ## 2. Single-run `Prog` frame induction (`Prog.Calls []` + `Writes` + `FramesOK`) -/

theorem agree_of_frames [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {fp : Footprint} {f : Regs → Regs} (hfr : fp.Frames f) (r : Regs)
    {l : Loc} (hov : ∀ w ∈ fp, w.overlaps l = false) :
    Agree [l] r (f r) :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore (hfr r) hov

/-! ## 3. Universal single-run -> two-run `SPairM` / `SPairAt` bridges -/

/-! ## 4. Observation equality helpers (`SameObs eraseValue`) -/

/-- No events appended on either run -> `SameObs er`. -/
theorem sameObs_of_events_eq {er : Event → Event} {s t s' t' : State}
    (h1 : t.events = s.events) (h2 : t'.events = s'.events) :
    SameObs er s t s' t' :=
  ⟨[], [], by simp [h1], by simp [h2], rfl⟩

/-- Identical single event appended on both runs -> `SameObs er` (e.g. `SB` barrier or
public-address `.memRead`). -/
theorem sameObs_of_events_push {er : Event → Event} {s t s' t' : State} {e : Event}
    (h1 : t.events = s.events.push e) (h2 : t'.events = s'.events.push e) :
    SameObs er s t s' t' :=
  ⟨[e], [e], by simp [h1], by simp [h2], rfl⟩

/-! ## 5. Single-step `LockstepCert` from `topLevel_spair_nsRE` -/

/-! ## 6. Generic `RegShape` -> exact post-state + `SPairM` on `__DecodeExecute` (all 38 pure reg tags) -/

theorem skipState_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_mem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_choiceState (ks : List Nat) (s : State) :
    (skipState ks s).choiceState = s.choiceState := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_regs (ks : List Nat) (s : State) : (skipState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_choiceOcc_congr (ks : List Nat) {s s' : State}
    (h : s.choiceOcc = s'.choiceOcc) :
    (skipState ks s).choiceOcc = (skipState ks s').choiceOcc := by
  induction ks generalizing s s' with
  | nil => exact h
  | cons k ks ih => exact ih (by simp [bumpState, h])

theorem skipSites_eq_skipState (ks : List Nat) (s : State) :
    skipSites ks s = .ok () (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [skipSites, skipState, List.foldl_cons, bind, EStateM.bind, PreSail.occLabel,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact ih (bumpState k s)

theorem bumps_run_exact (ks : List Nat) (k : Prog) (s : State) :
    (IsaWitness.Forms.Impl.BtiStep.bumps ks k).run s = k.run (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons a ks ih =>
    change (Prog.bump a (IsaWitness.Forms.Impl.BtiStep.bumps ks k)).run s = _
    simp only [Prog.run, bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact ih (bumpState a s)

theorem regShape_run_exact {see : Int} {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    {p : Prog} (hshape : IsaWitness.Release.Export.SvebM1b.RegShape see ks sites W fp p)
    (s : State)
    (hbti : btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false) :
    p.run s = .ok ()
      { skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := W (Register.SEE.set see s.regs) } := by
  obtain ⟨bti, rfl⟩ := hshape
  have hdec : ∀ (q : Prog),
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks q).run s =
        q.run (skipState ks { s with regs := Register.SEE.set see s.regs }) := fun q => by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    change (Prog.setRegs _ _ (IsaWitness.Forms.Impl.BtiStep.bumps ks q)).run s = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set]
    exact bumps_run_exact ks q _
  have hreg : ∀ u : State,
      (IsaWitness.Release.Export.SvebM1b.regProg sites W fp).run u =
        .ok () { skipState sites u with regs := W u.regs } := fun u => by
    unfold IsaWitness.Release.Export.SvebM1b.regProg
    refine (bumps_run_exact sites _ u).trans ?_
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set, pure, EStateM.pure, skipState_regs]
  refine (hdec _).trans ?_
  cases bti with
  | false =>
    change (IsaWitness.Release.Export.SvebM1b.regProg sites W fp).run _ = _
    refine (hreg _).trans ?_
    rw [skipState_regs]
  | true =>
    change (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
        IsaWitness.Release.Export.SvebM1b.regProg sites W fp)
      (IsaWitness.Release.Export.SvebM1b.regProg sites W fp)).run _ = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hbti,
      Bool.false_eq_true, ↓reduceIte]
    refine (hreg _).trans ?_
    rw [skipState_regs]

/-- Universal `RegShape` -> `SPairM` and `hok` on `__DecodeExecute .__A64 (d.encode x)`:
handles ALL pure register/ALU/shift/mul/csel/mov/bitfield/rev instructions in one theorem. -/
theorem regShape_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    {S₀ Lb : SLab}
    {see : Int} {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (hshape : ∀ c ∈ d.cases,
      IsaWitness.Release.Export.SvebM1b.RegShape see ks sites W fp (c.prog Rat x))
    (hfr : fp.Frames W)
    (hpc : Loc.field ._PC ∈ S₀.lab.pub)
    (hready : ∀ s, S₀.sinv s → UserReady form s)
    (hhalt : ∀ s, S₀.sinv s → haltedAt s.regs = false)
    (hbti : ∀ s, S₀.sinv s →
      btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hpub : ∀ l ∈ Lb.lab.pub,
      (l ∈ S₀.lab.pub ∧
        (Loc.bInt .SEE :: fp).all (fun w => !w.overlaps l) = true) ∨
      ∀ s s', SLow S₀ s s' →
        Agree [l] (W (Register.SEE.set see s.regs)) (W (Register.SEE.set see s'.regs)))
    (hinv : ∀ s, S₀.sinv s → Lb.lab.inv (W (Register.SEE.set see s.regs)))
    (hsinv : ∀ s, S₀.sinv s →
      Lb.sinv ({ skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
          regs := W (Register.SEE.set see s.regs) })) :
    SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
  have hdecA64 : ∀ (pc : Int) (s : State), S₀.sinv s →
      (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s =
        .ok () ({ skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
            regs := W (Register.SEE.set see s.regs) }) := by
    intro pc s hs
    have hu := hready s hs
    obtain ⟨c, hc, hctx⟩ := hv.covers s hu
    have hst := hv.step
    unfold FormData.Step at hst
    have hstep : (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s = (c.prog Rat x).run s := by
      split at hst
      · exact hst c hc Rat x pc s hu hctx
      · exact hst c hc Rat x pc s hu hctx
    rw [hstep]
    exact regShape_run_exact (hshape c hc) s (hbti s hs)
  have hsp : SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
    have h1 : SPairM eraseValue
        ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
        ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
        Lb Eq
        (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
      refine decodeExecute_spair_of_srule_R d.encode x hpc
        (fun s h _ => hready s h) hhalt
        (fun pc s e t h _ herr => by rw [hdecA64 pc s h] at herr; cases herr) ?_
      intro pc s s' _ _ hs
      unfold SPairAt
      rw [hdecA64 pc s hs.2.1, hdecA64 pc s' hs.2.2]
      refine ⟨trivial, sameObs_of_events_eq ?_ ?_, ?_, hsinv s hs.2.1, hsinv s' hs.2.2⟩
      · rw [skipState_events]; exact skipState_events ks _
      · rw [skipState_events]; exact skipState_events ks _
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro l hl
          rcases hpub l hl with ⟨hmem, hdisj⟩ | heq
          · have hsee_ov : (Loc.bInt .SEE).overlaps l = false := by
              have ha := List.all_eq_true.mp hdisj (.bInt .SEE) List.mem_cons_self
              simpa using ha
            have hfp_ov : ∀ w ∈ fp, w.overlaps l = false := by
              intro w hw
              have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ hw)
              simpa using ha
            have ha1 : Agree [l] s.regs (Register.SEE.set see s.regs) :=
              agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s.regs
                (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
            have ha2 : Agree [l] (Register.SEE.set see s.regs) (W (Register.SEE.set see s.regs)) :=
              agree_of_frames hfr _ hfp_ov
            have hb1 : Agree [l] s'.regs (Register.SEE.set see s'.regs) :=
              agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s'.regs
                (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
            have hb2 : Agree [l] (Register.SEE.set see s'.regs) (W (Register.SEE.set see s'.regs)) :=
              agree_of_frames hfr _ hfp_ov
            have h1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm
              (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans ha1 ha2)
            have h2 : Agree [l] s.regs s'.regs := fun l' hl' => by
              simp only [List.mem_singleton] at hl'; rw [hl']; exact hs.1.regs l hmem
            have h3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans hb1 hb2
            have h12 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
            have h123 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h12 h3
            exact h123 l (List.mem_singleton_self l)
          · exact heq s s' hs l (List.mem_singleton_self l)
        · rw [skipState_choiceState, skipState_choiceState, skipState_choiceState, skipState_choiceState]
          exact hs.1.choice
        · exact skipState_choiceOcc_congr sites (skipState_choiceOcc_congr ks hs.1.occ)
        · intro pa hpa
          rw [skipState_mem, skipState_mem, skipState_mem, skipState_mem]
          exact hs.1.mem pa (hpubMem pa hpa)
        · exact hinv s hs.2.1
        · exact hinv s' hs.2.2
    intro s s' hs
    have hr := h1 s s' ⟨hs.1, ⟨hs.2.1, trivial⟩, ⟨hs.2.2, trivial⟩⟩
    unfold SPairAt at hr ⊢
    cases h_1 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s <;>
      cases h_2 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s' <;>
      rw [h_1, h_2] at hr
    · exact hr
    · exact hr
    · exact hr
    · exact ⟨hr.1, hr.2.1, ⟨hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.2.1⟩⟩
  exact hsp

/-! ## 7. Generic `SelShape` -> exact post-state + `SPairM` on `__DecodeExecute` (`csel`/`csinc`/`csinv`/`csneg`) -/

/-- Exact post-state register update of a conditional select (`CSEL`/`CSINC`/`CSINV`/`CSNEG`),
including the optional SPE sample update. -/
def selExecRegs (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (r : Regs) : Regs :=
  let taken := IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE
  let r1 := IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt) taken o r
  if Register.SPESampleInFlight.get r1 then
    IsaWitness.Forms.Impl.Forms.Conditional.recordSample taken r1
  else r1

theorem selShape_run_exact {see : Int} {ks : List Nat} {incr invt : Bool}
    {o : IsaWitness.Forms.Impl.Forms.Conditional.Operands} {p : Prog}
    (hshape : IsaWitness.Release.Export.KitL1.SelShape see ks incr invt o p)
    (s : State)
    (hbti : btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false) :
    p.run s = .ok ()
      { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := selExecRegs incr invt o (Register.SEE.set see s.regs) } := by
  obtain ⟨bti, rfl⟩ := hshape
  have hdec : ∀ (q : Prog),
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks q).run s =
        q.run (skipState ks { s with regs := Register.SEE.set see s.regs }) := fun q => by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    change (Prog.setRegs _ _ (IsaWitness.Forms.Impl.BtiStep.bumps ks q)).run s = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set]
    exact bumps_run_exact ks q _
  have hsel : ∀ u : State,
      (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).run u =
        .ok () { skipState [4095, 669] u with regs := selExecRegs incr invt o u.regs } := fun u => by
    unfold IsaWitness.Forms.Impl.Forms.Conditional.execProg
    refine (bumps_run_exact [4095, 669] _ u).trans ?_
    simp only [IsaWitness.Forms.Impl.Forms.Conditional.branchProg,
      IsaWitness.Forms.Impl.Forms.Conditional.sampleProg, selExecRegs, skipState_regs,
      IsaWitness.Release.Export.SvebM1b.run_test, IsaWitness.Std.Prog.run_setRegs]
    cases IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition u.regs.PSTATE <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split <;> rfl
  refine (hdec _).trans ?_
  cases bti with
  | false =>
    change (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).run _ = _
    refine (hsel _).trans ?_
    rw [skipState_regs]
  | true =>
    change (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
        IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o)
      (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o)).run _ = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hbti,
      Bool.false_eq_true, ↓reduceIte]
    refine (hsel _).trans ?_
    rw [skipState_regs]

private theorem frames_after_bumps (ks : List Nat) (q : Prog)
    (h : (IsaWitness.Forms.Impl.BtiStep.bumps ks q).FramesOK) : q.FramesOK := by
  induction ks with
  | nil => exact h
  | cons a ks ih => cases h with | bump h => exact ih h

open IsaWitness.Forms.Impl.Forms.Conditional in
theorem selExecRegs_frames [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands) (r : Regs)
    (s : State) (hf : (execProg (.select incr invt) o).FramesOK)
    {l : Loc}
    (hx : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp o.Rd, w.overlaps l = false)
    (hspe : ∀ w ∈ IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint, w.overlaps l = false) :
    Agree [l] r (selExecRegs incr invt o r) := by
  unfold selExecRegs
  dsimp only
  unfold execProg at hf
  have ht := frames_after_bumps _ _ hf
  have hb : (branchProg (.select incr invt) (holds o.condition r.PSTATE) o).FramesOK := by
    cases ht with
    | test yes no => cases holds o.condition r.PSTATE <;> assumption
  cases hb with | setRegs hu hs =>
   cases hs with | test yes _ =>
    cases yes with | setRegs hr _ =>
      have h1 : Agree [l] r
          (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
            (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE) o r) :=
        agree_of_frames (hu s) r hx
      split
      · have h2 := agree_of_frames
          (hr s)
          (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
            (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE) o r) hspe
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
      · exact h1

/-- Universal `SelShape` -> `SPairM` on `__DecodeExecute .__A64 (d.encode x)`:
handles ALL conditional-select instructions (`CSEL`/`CSINC`/`CSINV`/`CSNEG`), including
secret-dependent `NZCV` conditions! -/
theorem selShape_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    {S₀ Lb : SLab}
    {see : Int} {ks : List Nat} {incr invt : Bool}
    {o : IsaWitness.Forms.Impl.Forms.Conditional.Operands}
    (x : d.Fields)
    (hshape : ∀ c ∈ d.cases,
      IsaWitness.Release.Export.KitL1.SelShape see ks incr invt o (c.prog Rat x))
    (hpc : Loc.field ._PC ∈ S₀.lab.pub)
    (hready : ∀ s, S₀.sinv s → UserReady form s)
    (hhalt : ∀ s, S₀.sinv s → haltedAt s.regs = false)
    (hbti : ∀ s, S₀.sinv s →
      btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hpub : ∀ l ∈ Lb.lab.pub,
      (l ∈ S₀.lab.pub ∧
        (Loc.bInt .SEE :: (IsaWitness.Forms.Impl.LdstKit.xFp o.Rd ++
          IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint)).all
          (fun w => !w.overlaps l) = true) ∨
      ∀ s s', SLow S₀ s s' →
        (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).FramesOK →
        Agree [l] (selExecRegs incr invt o (Register.SEE.set see s.regs))
          (selExecRegs incr invt o (Register.SEE.set see s'.regs)))
    (hinv : ∀ s, S₀.sinv s → Lb.lab.inv (selExecRegs incr invt o (Register.SEE.set see s.regs)))
    (hsinv : ∀ s, S₀.sinv s →
      Lb.sinv { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := selExecRegs incr invt o (Register.SEE.set see s.regs) }) :
    SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
  have hdecA64 : ∀ (pc : Int) (s : State), S₀.sinv s →
      (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s =
        .ok () { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
          regs := selExecRegs incr invt o (Register.SEE.set see s.regs) } := by
    intro pc s hs
    have hu := hready s hs
    obtain ⟨c, hc, hctx⟩ := hv.covers s hu
    have hst := hv.step
    unfold FormData.Step at hst
    have hstep : (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s = (c.prog Rat x).run s := by
      split at hst
      · exact hst c hc Rat x pc s hu hctx
      · exact hst c hc Rat x pc s hu hctx
    rw [hstep]
    exact selShape_run_exact (hshape c hc) s (hbti s hs)
  have h1 : SPairM eraseValue
      ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
      ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
      Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
    refine decodeExecute_spair_of_srule_R d.encode x hpc
      (fun s h _ => hready s h) hhalt
      (fun pc s e t h _ herr => by rw [hdecA64 pc s h] at herr; cases herr) ?_
    intro pc s s' _ _ hs
    unfold SPairAt
    rw [hdecA64 pc s hs.2.1, hdecA64 pc s' hs.2.2]
    refine ⟨trivial, sameObs_of_events_eq ?_ ?_, ?_, hsinv s hs.2.1, hsinv s' hs.2.2⟩
    · rw [skipState_events]; exact skipState_events ks _
    · rw [skipState_events]; exact skipState_events ks _
    · refine ⟨?_, ?_, ?_, ?_, hinv s hs.2.1, hinv s' hs.2.2⟩
      · intro l hl
        have hf : (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).FramesOK := by
          obtain ⟨c, hc, _⟩ := hv.covers s (hready s hs.2.1)
          obtain ⟨b, he⟩ := hshape c hc
          have hf := hv.framesOk c hc Rat x
          rw [he] at hf
          unfold IsaWitness.Std.BtiStep.decodePrefix at hf
          cases hf with
          | setRegs _ h =>
            have hq := frames_after_bumps _ _ h
            cases b with
            | false => exact hq
            | true => cases hq with | test _ hn => exact hn
        rcases hpub l hl with ⟨hmem, hdisj⟩ | heq
        · have hsee_ov : (Loc.bInt .SEE).overlaps l = false := by
            have ha := List.all_eq_true.mp hdisj (.bInt .SEE) List.mem_cons_self
            simpa using ha
          have hx_ov : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp o.Rd, w.overlaps l = false := by
            intro w hw
            have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
            simpa using ha
          have hspe_ov : ∀ w ∈ IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint,
              w.overlaps l = false := by
            intro w hw
            have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
            simpa using ha
          have ha1 : Agree [l] s.regs (Register.SEE.set see s.regs) :=
            agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s.regs
              (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
          have ha2 := selExecRegs_frames incr invt o (Register.SEE.set see s.regs) s hf hx_ov hspe_ov
          have hb1 : Agree [l] s'.regs (Register.SEE.set see s'.regs) :=
            agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s'.regs
              (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
          have hb2 := selExecRegs_frames incr invt o (Register.SEE.set see s'.regs) s hf hx_ov hspe_ov
          have h1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans ha1 ha2)
          have h2 : Agree [l] s.regs s'.regs := fun l' hl' => by
            simp only [List.mem_singleton] at hl'; rw [hl']; exact hs.1.regs l hmem
          have h3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans hb1 hb2
          have h12 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
          have h123 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h12 h3
          exact h123 l (List.mem_singleton_self l)
        · exact heq s s' hs hf l (List.mem_singleton_self l)
      · rw [skipState_choiceState, skipState_choiceState, skipState_choiceState, skipState_choiceState]
        exact hs.1.choice
      · exact skipState_choiceOcc_congr [4095, 669] (skipState_choiceOcc_congr ks hs.1.occ)
      · intro pa hpa
        rw [skipState_mem, skipState_mem, skipState_mem, skipState_mem]
        exact hs.1.mem pa (hpubMem pa hpa)
  intro s s' hs
  have hr := h1 s s' ⟨hs.1, ⟨hs.2.1, trivial⟩, ⟨hs.2.2, trivial⟩⟩
  unfold SPairAt at hr ⊢
  cases h_1 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s <;>
    cases h_2 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s' <;>
    rw [h_1, h_2] at hr
  · exact hr
  · exact hr
  · exact hr
  · exact ⟨hr.1, hr.2.1, ⟨hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.2.1⟩⟩

end IsaWitness.Release.Export.KitTwoRunStep
end
