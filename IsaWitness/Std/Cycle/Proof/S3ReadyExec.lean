/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Slice
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a

/-!
# S3 part (e1) `PartReadyExec`: readiness at decode

At the real pre-decode state `sX` of a classified word:
* `UserReady d.form sX` (`userReady_of_reachExec`): the user-context fields from `StepReady sX`; implementation
  parameters, census atoms and `SEE < 0` carried from the post-prefix state (`s4_chain`) through the fetch and the
  instruction setup (`SetupStable`); `SEE < seeIndex` since every form has `seeIndex ≥ 0`; `seeGe` because
  **`classifyForm` never returns a form with a SEE floor** (`classifyForm_seeFloor`: each of the 25 such forms is
  shadowed in `allForms` by earlier forms, by a kernel-checked cube-cover certificate);
* `Halted () sX = .ok false sX` (debug off);
* `CycleExecReady sX` (`reachExec_execInv_base`).
`MemPremises sX` is the one open piece: a named hypothesis (`memAtDecode`) of `s3_partReadyExec_of_gaps`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep (W)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-! ## SEE floors are never classified -/

/-- Every word of the cube `w &&& m = v` matches some form of `pre`: a form of `pre` whose pattern contains the
cube, with each of its reserved cubes either missing the cube or (recursively) covered. -/
private def cover (pre : List Form) (m v : BitVec 32) : Nat → Bool
  | 0 => false
  | n+1 => pre.any (fun g => (g.mask &&& ~~~m) == 0 && (v &&& g.mask) == g.value &&
      g.reserved.all (fun c => ((v ^^^ c.2) &&& m &&& c.1) != 0 || cover pre (m ||| c.1) (v ||| c.2) n))

/-- Walks `allForms`: every form with a SEE floor has its pattern covered by the forms before it. -/
private def chk (pre : List Form) : List Form → Bool
  | [] => true
  | f :: rest => (f.seeFloor.isNone || cover pre f.mask f.value 3) && chk (pre ++ [f]) rest

private theorem bit_cover {w m gm : BitVec 32} (h1 : gm &&& ~~~m = 0) : w &&& m &&& gm = w &&& gm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (BitVec.getLsbD · i) h1
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at e ⊢
  revert e; cases w.getLsbD i <;> cases m.getLsbD i <;> cases gm.getLsbD i <;> simp

private theorem bit_inter (w m c1 : BitVec 32) : w &&& (m ||| c1) = (w &&& m) ||| (w &&& c1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases w.getLsbD i <;> cases m.getLsbD i <;> cases c1.getLsbD i <;> simp

private theorem bit_miss (w m c1 : BitVec 32) : ((w &&& m) ^^^ (w &&& c1)) &&& m &&& c1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases w.getLsbD i <;> cases m.getLsbD i <;> cases c1.getLsbD i <;> simp

private theorem cover_sound (pre : List Form) : ∀ (n : Nat) (m v w : BitVec 32),
    cover pre m v n = true → w &&& m = v → ∃ g ∈ pre, matchesForm g w = true := by
  intro n
  induction n with
  | zero => intro m v w h; simp [cover] at h
  | succ n ih =>
    intro m v w h hw
    simp only [cover, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨g, hg, ⟨hgm, hgv⟩, hres⟩ := h
    have hmask : w &&& g.mask = g.value := by rw [← hgv, ← hw, bit_cover hgm]
    by_cases hmg : matchesForm g w = true
    · exact ⟨g, hg, hmg⟩
    · have hex : ∃ c ∈ g.reserved, w &&& c.1 = c.2 := by
        apply Classical.byContradiction
        intro hne
        apply hmg
        unfold matchesForm
        simp only [hmask, beq_self_eq_true, Bool.true_and, List.all_eq_true, bne_iff_ne, ne_eq]
        intro c hc e
        exact hne ⟨c, hc, e⟩
      obtain ⟨c, hc, hwc⟩ := hex
      rcases hres c hc with hmiss | hrec
      · exact absurd (by rw [← hw, ← hwc]; exact bit_miss w m c.1) hmiss
      · exact ih _ _ w hrec (by rw [bit_inter, hw, hwc])

private theorem chk_sound : ∀ (l pre : List Form), chk pre l = true →
    ∀ (xs : List Form) (a : Form) (bs : List Form), l = xs ++ a :: bs → a.seeFloor.isSome = true →
      cover (pre ++ xs) a.mask a.value 3 = true := by
  intro l
  induction l with
  | nil => intro pre _ xs a bs h; simp at h
  | cons f rest ih =>
    intro pre h xs a bs hl hs
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hf, hrest⟩ := h
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      rcases hf with hn | hc
      · simp [Option.isNone_iff_eq_none] at hn; simp [hn] at hs
      · simpa using hc
    | cons x xs' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨hx, hl'⟩ := hl
      have := ih (pre ++ [f]) hrest xs' a bs hl' hs
      simpa [List.append_assoc, hx] using this

private theorem chk_allForms : chk [] allForms = true := by decide +kernel

public section

/-- **SEE floors are never classified.** Every form with a SEE floor (`seeFloor = some _`: one reached only on the SEE
retry, 25 forms) is shadowed in `allForms` by earlier forms, so `classifyForm` never returns it. -/
theorem classifyForm_seeFloor {w : BitVec 32} {f : Form} (h : classifyForm w = some f) : f.seeFloor = none := by
  unfold classifyForm at h
  obtain ⟨hp, xs, bs, hl, hpre⟩ := List.find?_eq_some_iff_append.1 h
  cases hfl : f.seeFloor with
  | none => rfl
  | some k =>
    exfalso
    have hc := chk_sound allForms [] chk_allForms xs f bs hl (by simp [hfl])
    have hmask : w &&& f.mask = f.value := by
      unfold matchesForm at hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    obtain ⟨g, hg, hm⟩ := cover_sound xs 3 _ _ w (by simpa using hc) hmask
    have := hpre g hg
    simp [hm] at this

/-- Every form has a nonnegative SEE index. -/
theorem allForms_seeIndex : allForms.all (fun f => decide (-1 < f.seeIndex)) = true := by decide +kernel

theorem classifyForm_seeIndex {w : BitVec 32} {f : Form} (h : classifyForm w = some f) : -1 < f.seeIndex := by
  unfold classifyForm at h
  have hm := List.mem_of_find?_eq_some h
  have := List.all_eq_true.1 allForms_seeIndex f hm
  simpa using this

theorem classifyForm_of_classify {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) : classifyForm w = some d.form := by
  unfold classify at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · split at h
      · cases h; exact hf
      · cases h

end

/-! ## Readiness at decode -/

private theorem setupStable_bIntAll : SetupStable (fun r : Regs => r.bank_Int) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

public section

/-- **`UserReady` at the real pre-decode state**, for the form `classifyForm` returns. -/
theorem userReady_of_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {f : Form}
    (hReach : ReachExec s sF sX drawn w) (hcf : classifyForm w = some f) : UserReady f sX := by
  obtain ⟨hstep, -, -⟩ := reachExec_details_base inv s c acc H hReach
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, -⟩ := s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal
    H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have tr : ∀ {α : Type} {p : Regs → α}, SetupStable p → p sX.regs = p s4.regs := fun st => by
    have h1 := userMid_stable st sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans (st.fetch s4 _)
  have hFI : sX.regs.FeatureImpl = s4.regs.FeatureImpl := tr setupStable_featureImpl
  have hInt : sX.regs.bank_Int = s4.regs.bank_Int := tr setupStable_bIntAll
  have b64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s4.regs.bank_BitVec_64 k :=
    fun k h1 h2 h3 h4 h5 => tr (setupStable_b64 k h1 h2 h3 h4 h5)
  have hsee : Register.SEE.get sX.regs < 0 := by
    change sX.regs.bank_Int .SEE < 0
    rw [hInt]; exact hU4.seeClean
  have hidx := classifyForm_seeIndex hcf
  exact {
    el0 := hstep.user.el0
    aarch64 := hstep.user.aarch64
    aa64el0 := hstep.user.aa64el0
    seeLt := by omega
    seeGe := fun k hk => by rw [classifyForm_seeFloor hcf] at hk; cases hk
    noAArch32Above := hstep.user.noAArch32Above
    implementationParameters := implParams_of_fields hFI hInt hU4.implementationParameters
    securityEncoding := hstep.user.securityEncoding
    census := censusReady_of_fields (r1 := s4.regs) hFI hInt
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (b64 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      hU4.census }

/-- **(e1) without the memory premises**: at the real pre-decode state of a classified word, user-ready for the
form, not halted, and cycle-execute ready. From `S3HypBase` alone. -/
theorem readyExec_base {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} (hReach : ReachExec s sF sX drawn w) (hcl : classify inv w = some d) :
    UserReady d.form sX ∧ Halted () sX = .ok false sX ∧ CycleExecReady sX := by
  obtain ⟨hstep, -, -⟩ := reachExec_details_base inv s c acc H hReach
  obtain ⟨hExec, -, -⟩ := reachExec_execInv_base H hReach
  exact ⟨userReady_of_reachExec H hReach (classifyForm_of_classify hcl), halted_of_off hstep.off,
    (execW_iff.1 (execInv_iff.1 hExec).1).1⟩

/-- **(e1) `PartReadyExec`, with the one open piece as a named hypothesis.** -/
theorem s3_partReadyExec_of_gaps
    -- **Gap R1-M (open Doug question)**: the memory premises at the real pre-decode state of a classified word.
    (memAtDecode : ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc → ∀ sF sX drawn w (d : DecodedForm inv), ReachExec s sF sX drawn w →
        classify inv w = some d → Mem.Store.MemPremises sX) :
    PartReadyExec := by
  unfold PartReadyExec
  intro inv s c acc H sF sX drawn w d hReach hcl
  obtain ⟨hU, hHalt, hE⟩ := readyExec_base H.toS3HypBase hReach hcl
  exact ⟨hU, hHalt, hE, memAtDecode inv s c acc H sF sX drawn w d hReach hcl⟩

/-- **Non-vacuous satisfiability** of `readyExec_base` on the ADD-pilot chain. -/
theorem s3_readyExec_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF sX : State)
      (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) (d : DecodedForm inv),
      S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧ classify inv w = some d ∧
      UserReady d.form sX ∧ Halted () sX = .ok false sX ∧ CycleExecReady sX := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, d, hHyp, hReach, hcl⟩ := s3_reachExec_sat
  exact ⟨inv, s, c, acc, sF, sX, drawn, w, d, hHyp, hReach, hcl, readyExec_base hHyp hReach hcl⟩

end


/-- The 64-bit system registers are kept by the cycle prefix (the prefix writes only `_EDSCR`, `ShouldAdvanceIT` and
`ShouldAdvanceSS`). -/
private theorem reachFetch_b64 {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {s4 : State} {drawn : __InstrEnc × BitVec 32} (hRF : ReachFetch s s4 drawn)
    (k : Bank_BitVec_64) : s4.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hRF
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = W CyclePrefix.pipeRegister () s2 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  subst hs4 hsPrefEq
  show s2.regs.bank_BitVec_64 k = s0.regs.bank_BitVec_64 k
  rw [hSame1.1]

public section

/-- **The memory premises carry from the cycle start to the real pre-decode state** (`S3Hyp`, so the start state is
data-backed and has a translation configuration at `0`): features are kept, and `AlignmentEnforced` reads the
translation regime (kept: `cfgAt` agrees) and `SCTLR_EL1/EL2.A` (kept by the prefix, the fetch and the setup). -/
theorem memPremises_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3Hyp inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hM : Mem.Store.MemPremises s) : Mem.Store.MemPremises sX := by
  obtain ⟨hstep, -, -⟩ := reachExec_details_base inv s c acc H.toS3HypBase hReach
  obtain ⟨-, -, -, hFIX⟩ := reachExec_execInv H hReach
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFIX]
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := s4_chain inv s c acc H.toS3HypBase H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va =>
    (ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)).trans
      ((ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))
  have hb64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
    intro k h1 h2 h3 h4 h5
    have e := userMid_stable (setupStable_b64 k h1 h2 h3 h4 h5) sF .__A64 w hStepF hMid
    rw [hRegsF] at e
    exact (e.trans ((setupStable_b64 k h1 h2 h3 h4 h5).fetch s4 _)).trans (reachFetch_b64 H.toS3HypBase hRF k)
  have e1 := hb64 .SCTLR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := hb64 .SCTLR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (H.hdataBacked.cfg 0#64)
  obtain ⟨_, hFs⟩ := Translate.Proof.cfgAt_facts hc0
  obtain ⟨_, hFX⟩ := Translate.Proof.cfgAt_facts ((hCfgX 0#64).trans hc0)
  have hAs := hM.noAlignCheck
  rw [alignmentEnforced_of_regime H.ready.el0 H.ready.noAArch32Above hFs.v1 hFs.regime] at hAs
  refine ⟨(hfeat _).trans hM.lse2, (hfeat _).trans hM.noMTE2, ?_⟩
  rw [alignmentEnforced_of_regime hstep.user.el0 hstep.user.noAArch32Above hFX.v1 hFX.regime]
  simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, e1, e2]
  exact hAs

end

public section

/-- **(e1) PartReadyExec from the memory premises at the cycle start** (Doug's memory-configuration hypothesis). -/
theorem s3_partReadyExec_of_memStart
    (memStart : ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc → Mem.Store.MemPremises s) :
    PartReadyExec :=
  s3_partReadyExec_of_gaps fun inv s c acc H _ _ _ _ _ hReach _ =>
    memPremises_reachExec H hReach (memStart inv s c acc H)

/-- **(e1) `PartReadyExec`, closed**: the memory premises at the cycle start are the signed `memCfg` field. -/
theorem s3_partReadyExec : PartReadyExec :=
  s3_partReadyExec_of_memStart fun _ _ _ _ H => H.memCfg

/-- **(f) `PartRetire` from the census gaps** (R1 closed: `s3_partReadyExec`). -/
theorem s3_partRetire_of_census
    (formRun : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (d : DecodedForm inv),
      FormRunOutcome real inv
        (fun u => Register.__ThisInstrEnc.get u.regs = .__A64 ∧ Register.ShouldAdvanceIT.get u.regs = false) d)
    (seeRetryEnd : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
      (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
      ∀ sF sX sExec drawn w (d0 d : DecodedForm inv) (c0 : Case d0.witness.spec.Fields)
        (cs : Case d.witness.spec.Fields) (e : exception),
      ReachExec s sF sX drawn w → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      classifyAbove inv (Register.SEE.get sExec.regs) w = some d →
      (∀ fl, d.form.seeFloor = some fl → fl ≤ Register.SEE.get sExec.regs) →
      cs ∈ d.witness.spec.cases → cs.ctx.Holds sExec.regs →
      LdxpOverlap128Word w = false →
      ∀ sR, (cs.prog real d.fields).run sExec = .ok () sR →
        CycleExecReady sR ∧ Register.__ThisInstrEnc.get sR.regs = .__A64 ∧
          Register.ShouldAdvanceIT.get sR.regs = false)
    (earlyEnd : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
      (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
      ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs → LdxpOverlap128Word w = false →
      ∀ sMid, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid →
        sMid.regs.PSTATE.EL = 0#2 → ExecW sExec sMid) :
    PartRetire :=
  s3_partRetire_of_gaps s3_partReadyExec formRun seeRetryEnd earlyEnd

end


end IsaWitness.Std.Cycle.Proof
