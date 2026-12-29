/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.BranchOk
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.ModelIface.Step.Export.BranchWriteKeep
public import IsaWitness.Release.Export.Walk.Ready
public import IsaWitness.Release.Export.CardNoRetryDefs
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebRegFormFacts
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebRetArm
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.ExcCallOk
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.BranchGcs

/-! `BLR Xn` and `BR Xn`: what one execution does, for each register and for guarded and unguarded pages. `BLR` puts the address behind it into x30 and asks for `BTYPE = 2`,
`BR` changes no general register and asks for `BTYPE` 1 or 3. Neither writes memory, because `Ready` leaves out FEAT_GCS (with it, `BLR` also writes the guarded stack). With the facts about the instruction word that a step needs. -/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.IndirectBranch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.KitBranch (ProfKeeps branchProg_run_K returnAddress_eq userKeptV1_cycle)
open IsaWitness.Release.Export.SvebM1b (BtiShape ExtraKept UserKeptV1 btiCases_shapeG btiShape_run
  canon_eq_full case_transfer eretTop extraKept_of_ambient extraKept_of_endAgree
  gpr_of_ambient gpr_of_endAgree gpr_of_projRegs hfw_of_fetch hti_of_s3 kit_hend_of next_btypeNext
  normAddr_id reachFetchHyp reach_regs retWrite run_bump run_peek run_setRegs run_skip run_test
  site_bti site_mem userKeptV1_trans userKept_of_ambient)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release.Export.Walk (AtExec BranchOk Ready)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open Sail ArmFull ArmFull.Functions

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

local macro "uk_rfl" : tactic =>
  `(tactic| exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)


open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter writesOkL)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc)
open IsaWitness.Release.Export.GcsCallsPT (gcsPushPT_user profilePT_user)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.ExcCallOk (excCallOk_bti excCtx_of)

private theorem profileSafe : ∀ y ∈ profileWs, ∀ l ∈ rebuildAvoid, y.overlaps l = false := by decide +kernel
/-- Words whose forms call only the check of the branch target, the push onto the guarded stack and the profiler. -/
private theorem avoids_of_calls {ref w : BitVec 32} (writes : writesOkL rebuildAvoid ref = true)
    (calls : ((IsaWitness.Release.Export.Walk.candidates ref).all fun f => match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k = .branchTargetException) || decide (k = .gcsPush) || decide (k = .profile)) = true)
    (eq : IsaWitness.Release.Export.Walk.candidates w = IsaWitness.Release.Export.Walk.candidates ref) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w := by
  refine formAvoidsOkPL_of_checkL ?_ ?_
  · unfold writesOkL
    unfold IsaWitness.Release.Export.Walk.candidates at eq
    rw [eq]
    exact writes
  intro d hd k hk
  have hf : d.form ∈ IsaWitness.Release.Export.Walk.candidates ref := eq ▸ (show d.form ∈ IsaWitness.Release.Export.Walk.candidates w from form_mem_filter hd)
  have hc := List.all_eq_true.mp calls d.form hf
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc k hk with (e | e) | e <;> subst e
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (excCallOk_bti _ _ fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)), by simp⟩
  · exact ⟨[], .inr gcsPushPT_user, by simp⟩
  · exact ⟨_, .inr profilePT_user, profileSafe⟩

/-- Whether the page is guarded doesn't depend on the decoder's `SEE`. -/
theorem fetchGuarded_seeReset (s : State) (q : BitVec 64) : el0FetchGuarded? (seeReset s) q = el0FetchGuarded? s q := by
  unfold el0FetchGuarded?
  rw [IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

private theorem btypeNext_of_ambient {a b : Regs}
    (h : Footprint.restore CycleAmbient a b = a) :
    Register.BTypeNext.get b = Register.BTypeNext.get a := by
  have ag : Agree [.field .BTypeNext] a b :=
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h (by decide +kernel)
  have h1 := congrArg (fun r : Regs => Register.BTypeNext.get r) (ag _ (List.mem_singleton.mpr rfl))
  simpa [Loc.copy, Register.BTypeNext] using h1.symm

private theorem thisInstr_of_ambient {a b : Regs}
    (h : Footprint.restore CycleAmbient a b = a) :
    Register.__ThisInstr.get b = Register.__ThisInstr.get a := by
  have ag : Agree [.bBitVec_32 .__ThisInstr] a b :=
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h (by decide +kernel)
  have h1 := congrArg (fun r : Regs => Register.__ThisInstr.get r) (ag _ (List.mem_singleton.mpr rfl))
  simpa [Loc.copy, Register.__ThisInstr] using h1.symm

/-! ## `BLR` -/
theorem blr_nr (x : Branch.BLR.Fields) :
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.BLR.encode x) = true := by
  cases x with | mk rn =>
  revert rn; decide +kernel

theorem blr_cf (x : Branch.BLR.Fields) :
    classifyForm (Branch.BLR.encode x) = some Branch.BLR.form := by
  cases x with | mk rn =>
  revert rn; decide +kernel

theorem blr_av (x : Branch.BLR.Fields) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid (Branch.BLR.encode x) := by
  cases x with | mk rn =>
  exact avoids_of_calls (ref := Branch.BLR.encode ⟨0#5⟩) (by decide +kernel) (by decide +kernel) (by revert rn; decide +kernel)

theorem blr_ne_eret (x : Branch.BLR.Fields) :
    (Branch.BLR.encode x).extractLsb' 12 20 ≠ eretTop := by
  cases x with | mk rn =>
  revert rn; decide +kernel

private def blrBook (see : Int) (lr : BitVec 64) (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_INDCALL
    (Register.BTypeNext.set (2#2)
      (Register.R30.set lr (Register.SEE.set see r)))

/-- From the exported facts about `BL` and `BR`: their bookkeeping, one after the other, leaves what `BLR` leaves. -/
private theorem stepReady_blr (s : State) (see : Int) (lr : BitVec 64) (h : StepReady s) :
    StepReady { s with regs := blrBook see lr s.regs } := by
  have h1 := IsaWitness.Export.BranchWriteKeep.stepReady_link s see lr h
  have h2 := IsaWitness.Export.BranchWriteKeep.stepReady_indir _ see 2#2 h1
  have h3 := IsaWitness.Export.BranchWriteKeep.stepReady_dir _ see .BranchType_INDCALL (fun h => by cases h) h2
  have e : Register.Branchtypetaken.set .BranchType_INDCALL (Register.SEE.set see
      (Register.Branchtypetaken.set .BranchType_INDIR (Register.BTypeNext.set (2#2) (Register.SEE.set see
        (Register.Branchtypetaken.set .BranchType_DIRCALL (Register.R30.set lr (Register.SEE.set see s.regs))))))) = blrBook see lr s.regs := by
    simp [blrBook, Register.Branchtypetaken, Register.BTypeNext, Register.SEE, Regs.ref_Int, Register.R30]
  exact (congrArg (fun r => StepReady { s with regs := r }) e).mp h3

private theorem blr_prog_run_K (rn : BitVec 5) (s : State)
    (hgcs : Branch.gcsPushAt s.regs = false)
    (K : State → Prop)
    (hK : ∀ st : State,
      st.regs = Register.Branchtypetaken.set .BranchType_INDCALL
        (Register.BTypeNext.set (2#2)
          (Register.R30.set (Branch.BL.returnAddress s.regs) s.regs)) →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (Branch.Indirect.callProgram rn).run s = .ok () t ∧
      ∃ u, K u ∧
        t.regs = retWrite
          (Branch.normalizedAddress
            (Register.Branchtypetaken.set .BranchType_INDCALL
              (Register.BTypeNext.set (2#2)
                (Register.R30.set (Branch.BL.returnAddress s.regs) s.regs)))
            (Branch.Indirect.target rn s.regs))
          u.regs ∧
        t.mem = u.mem := by
  unfold Branch.Indirect.callProgram Branch.Indirect.pushThenLink
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4004 s
  rw [h1, run_peek]
  obtain ⟨s2, h2, r2, m2⟩ := run_skip Branch.gcsPushSites s1
  rw [h2]
  unfold IsaWitness.Forms.Impl.SimdAccess.testRegs
  rw [run_test]
  have hr2 : s2.regs = s.regs := r2.trans r1
  have hm2 : s2.mem = s.mem := m2.trans m1
  have hg2 : Branch.gcsPushAt s2.regs = false := by rw [hr2]; exact hgcs
  simp only [hg2, Bool.false_eq_true, ↓reduceIte]
  unfold Branch.Indirect.linkTarget Branch.Indirect.setNext
  rw [run_peek, run_setRegs, run_setRegs]
  let r4 : Regs :=
    Register.BTypeNext.set (2#2)
      (Register.R30.set (Branch.BL.returnAddress s2.regs) s2.regs)
  let s4 : State := { s2 with regs := r4 }
  obtain ⟨t, ht, u, ku, et, mt⟩ :=
    branchProg_run_K (Branch.Indirect.target rn s1.regs) .BranchType_INDCALL false s4 K
      (fun st hst hmem => hK st (by rw [hst]; dsimp only [s4, r4]; rw [hr2]) (hmem.trans hm2))
      hprof
  refine ⟨t, ht, u, ku, ?_, mt⟩
  rw [et]; dsimp only [s4, r4]; rw [r1, hr2]

/-- What one execution of `BLR Xn` leaves, before the end of the cycle. -/
private structure BlrMidBti (rn : BitVec 5) (see : Int) (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = a.regs.gpr.set 30 (a.regs._PC + 4#64) (by decide)
  mem : b.mem = a.mem
  pc : b.regs._PC = Branch.normalizedAddress
    (blrBook see (a.regs._PC + 4#64) a.regs)
    (Branch.Indirect.target rn a.regs)
  taken : Register.__BranchTaken.get b.regs = true
  btypeNext : Register.BTypeNext.get b.regs = 2#2
  thisInstr : Register.__ThisInstr.get b.regs = Register.__ThisInstr.get a.regs

/-- `BLR Xn` runs without a fault wherever the word can be executed, on a guarded page too, and leaves `BlrMidBti`. -/
private theorem blr_mid {s : State} {pc : BitVec 64} {w : BitVec 32} {x : Branch.BLR.Fields} (r : Ready s pc w) (bt : BranchOk s)
    (cf : classifyForm w = some Branch.BLR.form) (enc : Branch.BLR.encode x = w) :
    ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ BlrMidBti x.Rn Branch.BLR.form.seeIndex e b := by
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  let shape := BtiShape Branch.BLR.form.seeIndex [4005] (Branch.Indirect.callProgram x.Rn)
  have hExecProg : ∀ a, AtExec s w a → ∀ p, shape p →
      ∃ b, p.run a = .ok () b ∧ BlrMidBti x.Rn Branch.BLR.form.seeIndex a b := by
    rintro a ⟨sf, drawn, hre⟩ p hp
    have hb0 := site_bti IsaWitness.Export.S4.s4_fetchInstr Branch.BLR.form.seeIndex B.H hre bt
    have hR0 : StepReady a :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    obtain ⟨-, -, eu, -, -⟩ := site_mem Branch.BLR.form.seeIndex H hre
    have hSR := eu.1.1.1.1
    have hFr := eu.1.1.2.1
    have hgcs0 := IsaWitness.Release.Export.ExcCallOk.gcsOff
      (IsaWitness.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hlr : Branch.BL.returnAddress (Register.SEE.set Branch.BLR.form.seeIndex a.regs) = a.regs._PC + 4#64 :=
      returnAddress_eq _
    have hWK := stepReady_blr a Branch.BLR.form.seeIndex (a.regs._PC + 4#64) hR0
    let K : State → Prop := fun st =>
      StepReady st ∧
      st.regs.gpr = a.regs.gpr.set 30 (a.regs._PC + 4#64) (by decide) ∧
      st.mem = a.mem ∧
      UserKeptV1 a.regs st.regs ∧
      Register.BTypeNext.get st.regs = 2#2 ∧
      Register.__ThisInstr.get st.regs = Register.__ThisInstr.get a.regs
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hu, hbn, hti⟩ => by
      obtain ⟨t2, hprun, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op hprun
      exact ⟨t2, hprun, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm,
        userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩,
        (btypeNext_of_ambient rest).trans hbn, (thisInstr_of_ambient rest).trans hti⟩
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ hp a (by
      intro y hy
      unfold btiFault at hb0 ⊢
      rw [hy]; exact hb0)
    have hgcs : Branch.gcsPushAt s'.regs = false := by
      rw [e']
      exact IsaWitness.Forms.TwoRun.gcsPushAt_off hgcs0
    have htarget : Branch.Indirect.target x.Rn s'.regs = Branch.Indirect.target x.Rn a.regs := by
      rw [e']; rfl
    have hret : Branch.BL.returnAddress s'.regs = a.regs._PC + 4#64 := by
      rw [e']; exact hlr
    obtain ⟨t1, hok, u', ⟨-, ug, um, uk, ubn, uti⟩, et, mt⟩ :=
      blr_prog_run_K x.Rn s' hgcs K
        (fun st h1 h2 => by
          have hreg : st.regs = blrBook Branch.BLR.form.seeIndex (a.regs._PC + 4#64) a.regs := by
            rw [h1, hret, e']; rfl
          refine ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { a with regs := blrBook Branch.BLR.form.seeIndex (a.regs._PC + 4#64) a.regs })
            hreg hWK, ?_, h2.trans m', ?_, ?_, ?_⟩
          · rw [hreg]; rfl
          · rw [hreg]; uk_rfl
          · rw [hreg]; rfl
          · rw [hreg]; rfl)
        hprofK
    refine ⟨t1, hrun.trans hok, ?_, ?_, mt.trans um, ?_, ?_, ?_, ?_⟩
    · rw [et]; exact userKeptV1_trans uk (by uk_rfl)
    · rw [et]; exact ug
    · rw [et, hret, htarget, e']; rfl
    · rw [et]; rfl
    · rw [et]; exact ubn
    · rw [et]; exact uti
  intro a e d cs hr hf
  have go := fun (d' : DecodedForm fullInventory) (hd : classify fullInventory w = some d')
      (k : Case d'.witness.spec.Fields) (hk : k ∈ d'.witness.spec.cases) =>
    hExecProg a hr _ (case_transfer I₀ rfl (real := Rat) H.invCanon Branch.BLR.form Branch.BLR.data
      rfl w cf x enc shape (btiCases_shapeG Branch.BLR.exec _ [4005] x _ rfl Rat) d' hd k hk)
  obtain ⟨hcs, _, harm⟩ := hf
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
  · exact ⟨rfl, go d hd cs hcs⟩
  · obtain ⟨_, hok, _⟩ := go d0 hd0 c0 hc0
    rw [hok] at herr
    cases herr

/-- `BLR Xn` runs without a fault wherever the word can be executed, on a guarded page too: the address behind it is in x30, and the machine asks for `BTYPE = 2`. Memory stays, and the next address is the register's value if that lies below 2^55. -/
theorem blr_run {s : State} {pc : BitVec 64} {w : BitVec 32} {x : Branch.BLR.Fields} (r : Ready s pc w) (bt : BranchOk s)
    (cf : classifyForm w = some Branch.BLR.form) (enc : Branch.BLR.encode x = w) :
    ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ UserKeptV1 e.regs b.regs ∧
        b.regs.gpr = e.regs.gpr.set 30 (e.regs._PC + 4#64) (by decide) ∧ b.mem = e.mem ∧
        ((Branch.Indirect.target x.Rn e.regs).toNat < 2 ^ 55 → b.regs._PC = Branch.Indirect.target x.Rn e.regs) ∧
        Register.__BranchTaken.get b.regs = true ∧ Register.BTypeNext.get b.regs = 2#2 ∧
        Register.__ThisInstr.get b.regs = Register.__ThisInstr.get e.regs := by
  intro a e d cs hr hf
  obtain ⟨he, b, hb, m⟩ := blr_mid r bt cf enc hr hf
  exact ⟨he, b, hb, m.kept, m.gpr, m.mem, fun low => by rw [m.pc, normAddr_id _ _ low], m.taken, m.btypeNext, m.thisInstr⟩

/-! ## `BR` -/
theorem br_nr (x : Branch.BR.Fields) :
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.BR.encode x) = true := by
  cases x with | mk rn =>
  revert rn; decide +kernel

theorem br_cf (x : Branch.BR.Fields) :
    classifyForm (Branch.BR.encode x) = some Branch.BR.form := by
  cases x with | mk rn =>
  revert rn; decide +kernel

theorem br_av (x : Branch.BR.Fields) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid (Branch.BR.encode x) := by
  cases x with | mk rn =>
  exact avoids_of_calls (ref := Branch.BR.encode ⟨0#5⟩) (by decide +kernel) (by decide +kernel) (by revert rn; decide +kernel)

theorem br_ne_eret (x : Branch.BR.Fields) :
    (Branch.BR.encode x).extractLsb' 12 20 ≠ eretTop := by
  cases x with | mk rn =>
  revert rn; decide +kernel

private def brBook (see : Int) (next : BitVec 2) (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_INDIR (Register.BTypeNext.set next (Register.SEE.set see r))

/-- Which of the two it is depends on the register and on the page. -/
theorem jumpType_cases (rn : BitVec 5) (r : Regs) : Branch.Indirect.jumpType rn r = 1#2 ∨ Branch.Indirect.jumpType rn r = 3#2 := by
  unfold Branch.Indirect.jumpType
  repeat' split
  all_goals simp

private def brRegs (rn : BitVec 5) (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_INDIR (Register.BTypeNext.set (Branch.Indirect.jumpType rn r) r)

private theorem br_prog_run_K (rn : BitVec 5) (s : State) (K : State → Prop)
    (hK : ∀ st : State, st.regs = brRegs rn s.regs → st.mem = s.mem → K st) (hprof : ProfKeeps K) :
    ∃ t, (Branch.Indirect.program rn).run s = .ok () t ∧
      ∃ u, K u ∧ t.regs = retWrite (Branch.normalizedAddress (brRegs rn s.regs) (Branch.Indirect.target rn s.regs)) u.regs ∧ t.mem = u.mem := by
  unfold Branch.Indirect.program Branch.Indirect.takeTarget Branch.Indirect.setNext
  obtain ⟨s', run, hr, hm⟩ := run_bump 4004 s
  rw [run _, run_peek, run_peek, run_setRegs]
  obtain ⟨t, ht, u, ku, et, mt⟩ := branchProg_run_K (Branch.Indirect.target rn s'.regs)
    .BranchType_INDIR false { s' with regs := (Register.BTypeNext.set (Branch.Indirect.jumpType rn s'.regs) s'.regs) } K
    (fun st h1 h2 => hK st (by rw [h1, ← hr]; rfl) (h2.trans hm)) hprof
  exact ⟨t, ht, u, ku, by rw [← hr]; exact et, mt⟩

/-- What one execution of `BR Xn` leaves, before the end of the cycle. -/
private structure BrMidBti (rn : BitVec 5) (see : Int) (a b : State) : Prop where
  kept : UserKeptV1 a.regs b.regs
  gpr : b.regs.gpr = a.regs.gpr
  mem : b.mem = a.mem
  pc : b.regs._PC = Branch.normalizedAddress
    (brBook see (Branch.Indirect.jumpType rn (Register.SEE.set see a.regs)) a.regs)
    (Branch.Indirect.target rn a.regs)
  taken : Register.__BranchTaken.get b.regs = true
  btypeNext : Register.BTypeNext.get b.regs = 1#2 ∨ Register.BTypeNext.get b.regs = 3#2
  thisInstr : Register.__ThisInstr.get b.regs = Register.__ThisInstr.get a.regs

/-- `BR Xn` runs without a fault wherever the word can be executed, on a guarded page too, and leaves `BrMidBti`. -/
private theorem br_mid {s : State} {pc : BitVec 64} {w : BitVec 32} {x : Branch.BR.Fields} (r : Ready s pc w) (bt : BranchOk s)
    (cf : classifyForm w = some Branch.BR.form) (enc : Branch.BR.encode x = w) :
    ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ BrMidBti x.Rn Branch.BR.form.seeIndex e b := by
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  let shape := BtiShape Branch.BR.form.seeIndex [4007] (Branch.Indirect.program x.Rn)
  have hExecProg : ∀ a, AtExec s w a → ∀ p, shape p →
      ∃ b, p.run a = .ok () b ∧ BrMidBti x.Rn Branch.BR.form.seeIndex a b := by
    rintro a ⟨sf, drawn, hre⟩ p hp
    have hb0 := site_bti IsaWitness.Export.S4.s4_fetchInstr Branch.BR.form.seeIndex B.H hre bt
    have hR0 : StepReady a :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_indir a Branch.BR.form.seeIndex
      (Branch.Indirect.jumpType x.Rn (Register.SEE.set Branch.BR.form.seeIndex a.regs)) hR0
    let K : State → Prop := fun st =>
      StepReady st ∧
      st.regs.gpr = a.regs.gpr ∧
      st.mem = a.mem ∧
      UserKeptV1 a.regs st.regs ∧
      (Register.BTypeNext.get st.regs = 1#2 ∨ Register.BTypeNext.get st.regs = 3#2) ∧
      Register.__ThisInstr.get st.regs = Register.__ThisInstr.get a.regs
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hu, hbn, hti⟩ => by
      obtain ⟨t2, hprun, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op hprun
      exact ⟨t2, hprun, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm,
        userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩,
        by rw [btypeNext_of_ambient rest]; exact hbn, (thisInstr_of_ambient rest).trans hti⟩
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ hp a (by
      intro y hy
      unfold btiFault at hb0 ⊢
      rw [hy]; exact hb0)
    have htarget : Branch.Indirect.target x.Rn s'.regs = Branch.Indirect.target x.Rn a.regs := by
      rw [e']; rfl
    obtain ⟨t1, hok, u', ⟨-, ug, um, uk, ubn, uti⟩, et, mt⟩ :=
      br_prog_run_K x.Rn s' K
        (fun st h1 h2 => by
          have hreg : st.regs = brBook Branch.BR.form.seeIndex (Branch.Indirect.jumpType x.Rn (Register.SEE.set Branch.BR.form.seeIndex a.regs)) a.regs := by
            rw [h1, e']; rfl
          refine ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { a with regs := brBook Branch.BR.form.seeIndex (Branch.Indirect.jumpType x.Rn (Register.SEE.set Branch.BR.form.seeIndex a.regs)) a.regs })
            hreg hWK, ?_, h2.trans m', ?_, ?_, ?_⟩
          · rw [hreg]; rfl
          · rw [hreg]; uk_rfl
          · rw [hreg]; exact jumpType_cases _ _
          · rw [hreg]; rfl)
        hprofK
    refine ⟨t1, hrun.trans hok, ?_, ?_, mt.trans um, ?_, ?_, ?_, ?_⟩
    · rw [et]; exact userKeptV1_trans uk (by uk_rfl)
    · rw [et]; exact ug
    · rw [et, htarget, e']; rfl
    · rw [et]; rfl
    · rw [et]; exact ubn
    · rw [et]; exact uti
  intro a e d cs hr hf
  have go := fun (d' : DecodedForm fullInventory) (hd : classify fullInventory w = some d')
      (k : Case d'.witness.spec.Fields) (hk : k ∈ d'.witness.spec.cases) =>
    hExecProg a hr _ (case_transfer I₀ rfl (real := Rat) H.invCanon Branch.BR.form Branch.BR.data
      rfl w cf x enc shape (btiCases_shapeG Branch.BR.exec _ [4007] x _ rfl Rat) d' hd k hk)
  obtain ⟨hcs, _, harm⟩ := hf
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
  · exact ⟨rfl, go d hd cs hcs⟩
  · obtain ⟨_, hok, _⟩ := go d0 hd0 c0 hc0
    rw [hok] at herr
    cases herr

/-- `BR Xn` runs without a fault wherever the word can be executed, on a guarded page too: no general register changes, and the machine asks for `BTYPE` 1 or 3. Memory stays, and the next address is the register's value if that lies below 2^55. -/
theorem br_run {s : State} {pc : BitVec 64} {w : BitVec 32} {x : Branch.BR.Fields} (r : Ready s pc w) (bt : BranchOk s)
    (cf : classifyForm w = some Branch.BR.form) (enc : Branch.BR.encode x = w) :
    ∀ {a e : State} {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields},
      AtExec s w a → ExecForm Rat fullInventory w a e d cs →
      e = a ∧ ∃ b, (cs.prog Rat d.fields).run e = .ok () b ∧ UserKeptV1 e.regs b.regs ∧
        b.regs.gpr = e.regs.gpr ∧ b.mem = e.mem ∧
        ((Branch.Indirect.target x.Rn e.regs).toNat < 2 ^ 55 → b.regs._PC = Branch.Indirect.target x.Rn e.regs) ∧
        Register.__BranchTaken.get b.regs = true ∧ (Register.BTypeNext.get b.regs = 1#2 ∨ Register.BTypeNext.get b.regs = 3#2) ∧
        Register.__ThisInstr.get b.regs = Register.__ThisInstr.get e.regs := by
  intro a e d cs hr hf
  obtain ⟨he, b, hb, m⟩ := br_mid r bt cf enc hr hf
  exact ⟨he, b, hb, m.kept, m.gpr, m.mem, fun low => by rw [m.pc, normAddr_id _ _ low], m.taken, m.btypeNext, m.thisInstr⟩

end IsaWitness.Release.Export.IndirectBranch
end
