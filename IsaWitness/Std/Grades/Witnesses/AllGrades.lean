/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Witnesses.CT0
public import IsaWitness.Std.Grades.Interface.Speculative
public import IsaWitness.Std.Grades.Interface.Evidence

/-!
# Non-Vacuity Witnesses for All Grade Families (D1640, Deliverable 2)

Exhibits 1 passing/clean witness and 1 failing/leaky witness for EVERY grade
family (CT0Full witnesses live in `Witnesses.CT0`; zero `sorry`, zero `axiom`,
zero `ArmFull` opens):
1. **CT1**: clean DIT-window witness (`ct1_clean_witness`) and DIT=0 failure
   (`ct1_fail_dit_off`).
2. **CT2.R0–R4**: clean zero-residue witness (`ct2_r4_clean_witness`) and
   unscrubbed scratch-write failure (`ct2_r2_fail_unscrubbed`).
3. **CT-S0 / CT-S1**: SLS structural pass (`RET; SB` by `decide`) and fail
   (bare `RET`), plus CT-S1 clean & leaky `SpecModel` witnesses.
4. **CT-T / CT-P**: passing (`|t|=1.2 < 4.5`) and failing (`|t|=12.4 >= 4.5`)
   `TimingEvidence`, plus CT-P clean & leaky `PhysLeakModel` witnesses.
5. **FR0 / FR1 / FR2**: fault-free pass/fail for FR0 & FR1, and single-fault
   pass/fail under `FaultKind.skipInsn` for FR2.
-/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace IsaWitness.Std.Grades.Witnesses
set_option autoImplicit false

private theorem pc_ne_add4_all (x : BitVec 64) : x ≠ x + 4#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

theorem stepAdv4_twoRun :
    TwoRunStepFull stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ t₁ t₂ _ _ hlow hs₁ hs₂
    subst hs₁; subst hs₂
    refine ⟨?_, ?_, trivial, trivial⟩
    · unfold gradeCycleObs gradeEventDelta
      simp [hlow.1]
    · refine ⟨by simp [hlow.1], ?_, fun pa hpa => hlow.2.2 pa hpa⟩
      exact ⟨(fun l hl => by cases hl), hlow.2.1.2.1, hlow.2.1.2.2⟩
  · intro s₁ s₂ _ _ _
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

theorem stepAdv4_ct0Full (pc0 : BitVec 64) :
    CT0Full stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0) :=
  ct0Full_of_twoRunStepFull stepAdv4_twoRun (ct0Full_clean_haltLowDet pc0)

/-! ## 1. CT1 (Clean + DIT=0 Failure) -/

def dummyMemCfg : IsaWitness.Std.MemModel.ChipMemConfig :=
  { variant := IsaWitness.Std.MemModel.Variant.el0Default
  , admissible := ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, rfl, rfl⟩ }

def sampleGradeCfg : GradeConfig :=
  { dit := true, sb := true, ssbs := true, csv2 := true, csv3 := true,
    bti := true, pac := true, memConfig := dummyMemCfg }

theorem sampleGradeCfg_admissible : GradeConfig.Admissible sampleGradeCfg :=
  ⟨fun _ => rfl, dummyMemCfg.admissible⟩

theorem ct1_clean_witness (pc0 : BitVec 64) :
    CT1 sampleGradeCfg stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0)
      (fun _ => True) (fun _ => True) (fun _ w => w = 0x91000400#32)
      (fun w => w = 0x91000400#32) (fun w => w = 0x91000400#32) (fun _ _ => True) := by
  refine ⟨rfl, stepAdv4_ct0Full pc0, fun _ _ _ _ _ _ _ w _ _ _ _ hw => ?_⟩
  exact ⟨hw, fun _ => ⟨trivial, hw⟩, fun _ => trivial⟩

theorem ct1_fail_dit_off (s₀ : State) :
    ¬ CT1 sampleGradeCfg stepAdv4 [] pubAllExcept2000 (fun _ => True)
      (haltAt4 s₀.regs._PC) (fun _ => True) (fun _ => False)
      (fun _ w => w = 0x91000400#32) (fun _ => True) (fun _ => True) (fun _ _ => True) := by
  intro hct1
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact (hct1.2.2 1 0 s₀ s₀ t₀ _ [] 0x91000400#32 trivial hr (by decide)
    (RunN.zero s₀) rfl).2.1 trivial |>.1

/-! ## 2. CT2.R0–R4 (Clean Residue + Unscrubbed Memory Fail) -/

def emptyABI : ResidueABI :=
  { calleeSaved := [], pubArgRegs := [], declSecretOutRegs := [],
    declSecretOutMem := fun _ => False }

theorem ct2_r4_clean_witness (pc0 : BitVec 64) :
    CT2_R4 stepAdv4 [] pubAllExcept2000 (fun _ => True) (haltAt4 pc0)
      emptyABI [] [] [] [] False True := by
  refine ⟨⟨⟨⟨⟨stepAdv4_ct0Full pc0,
    (fun _ _ _ _ _ _ l hl => by cases hl),
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ l hl => by cases hl)⟩,
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ l hl => by cases hl)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ hr₁ hr₂ pa hwr _ => ?_⟩,
    fun h => False.elim h⟩, Or.inl trivial⟩
  have hno : ∀ n s t obs, RunN stepAdv4 n s t obs → ¬ writtenPA obs pa := by
    intro n s t obs hr
    induction hr with
    | zero _ =>
      rintro ⟨c, hc, _⟩; cases hc
    | succ hs _ ih =>
      subst hs
      rintro ⟨c, hc, e, he, _⟩
      rcases List.mem_cons.mp hc with rfl | htl
      · unfold gradeCycleObs gradeEventDelta at he
        simp at he
      · exact ih ⟨c, htl, e, he, ‹_›⟩
  rcases hwr with h1 | h2
  · exact False.elim (hno _ _ _ _ (runToHalt_to_runN hr₁) h1)
  · exact False.elim (hno _ _ _ _ (runToHalt_to_runN hr₂) h2)

/-- Failing CT2.R2 witness: copies secret byte from `0x2000` into scratch `0x3000`
    and leaves it unscrubbed at halt (emitting a `memWrite` event at `0x3000`). -/
def stepWriteSecret (s t : State) : Prop :=
  let ev : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (s.mem.get? 0x2000) none
  t = { s with
        regs := { s.regs with _PC := s.regs._PC + 4#64 }
      , mem := match s.mem.get? 0x2000 with | some b => s.mem.insert 0x3000 b | none => s.mem
      , events := s.events.push ev }

theorem ct2_r2_fail_unscrubbed (s₀ : State) :
    ¬ CT2_R2 stepWriteSecret [] (fun pa => pa ≠ 0x2000 ∧ pa ≠ 0x3000)
      (fun _ => True) (haltAt4 s₀.regs._PC) emptyABI [] [] := by
  intro hr2
  let s₁ : State := { s₀ with mem := (s₀.mem.insert 0x3000 9#8).insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := (s₀.mem.insert 0x3000 9#8).insert 0x2000 1#8 }
  let ev₁ : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (some 0#8) none
  let ev₂ : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (some 1#8) none
  let t₁ : State := { s₁ with
      regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 }
    , mem := s₁.mem.insert 0x3000 0#8
    , events := s₁.events.push ev₁ }
  let t₂ : State := { s₂ with
      regs := { s₂.regs with _PC := s₂.regs._PC + 4#64 }
    , mem := s₂.mem.insert 0x3000 1#8
    , events := s₂.events.push ev₂ }
  have hlow : LowEq (SecPolicy.ofLocs [] (fun pa => pa ≠ 0x2000 ∧ pa ≠ 0x3000)) s₁ s₂ := by
    refine ⟨rfl, ⟨(fun l hl => by cases hl), rfl, rfl⟩, fun pa ⟨h1, h2⟩ => ?_⟩
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm h1, Ne.symm h2]
  have hs₁ : stepWriteSecret s₁ t₁ := by simp [stepWriteSecret, s₁, t₁, ev₁]
  have hs₂ : stepWriteSecret s₂ t₂ := by simp [stepWriteSecret, s₂, t₂, ev₂]
  have hrt₁ : RunToHalt stepWriteSecret (haltAt4 s₀.regs._PC) 1 s₁ t₁
      [gradeCycleObs s₁ t₁] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) hs₁ (RunToHalt.done rfl)
  have hrt₂ : RunToHalt stepWriteSecret (haltAt4 s₀.regs._PC) 1 s₂ t₂
      [gradeCycleObs s₂ t₂] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) hs₂ (RunToHalt.done rfl)
  have hwr : writtenPA [gradeCycleObs s₁ t₁] 0x3000 := by
    refine ⟨gradeCycleObs s₁ t₁, List.mem_cons_self, gradeEraseValue ev₁, ?_,
      0x3000, 1, some 0x3000, .AK_ttw (), none, none, rfl, Nat.le_refl _, by decide⟩
    unfold gradeCycleObs gradeEventDelta
    simp [t₁, Array.toList_extract]
  have hres := hr2.2 1 1 s₁ s₂ t₁ t₂ _ _ trivial trivial hlow hrt₁ hrt₂
    0x3000 (Or.inl hwr) id
  rcases hres with heq | ⟨hrest, _⟩
  · simp [t₁, t₂] at heq
  · simp only [t₁, s₁, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at hrest
    simp at hrest

/-! ## 3. CT-S0 (SLS Structural Check by `decide`) & CT-S1 -/

/-- Structural SLS checker: every `RET` (`0xd65f03c0`) must be immediately
    followed by `SB` (`0xd50330ff`). -/
def checkSlsImg : CodeImage → Bool
  | [] => true
  | [(_, w)] => w != 0xd65f03c0#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    (w₁ != 0xd65f03c0#32 || w₂ == 0xd50330ff#32) && checkSlsImg rest

def slsCheck : SpecVariantCheck :=
  { variant := .sls, decidedOk := checkSlsImg, hwBacked := fun _ => false }

theorem ctS0_pass_sls :
    CT_S0 sampleGradeCfg [(0x1000#64, 0xd65f03c0#32), (0x1004#64, 0xd50330ff#32)] [slsCheck] := by
  intro c hc
  rcases List.mem_singleton.mp hc with rfl
  left; simp [slsCheck, checkSlsImg]

theorem ctS0_fail_sls :
    ¬ CT_S0 sampleGradeCfg [(0x1000#64, 0xd65f03c0#32)] [slsCheck] := by
  intro h
  rcases h slsCheck (List.mem_singleton_self _) with h1 | h2
  · simp [slsCheck, checkSlsImg] at h1
  · simp [slsCheck] at h2

theorem ctS1_clean_witness :
    CT_S1 ({ window := 32, specRun := fun _ (o : Nat) => o = 0 } : SpecModel Nat)
      [] pubAllExcept2000 (fun _ => True) := by
  intro _ _ _ _ _ _ _ h1 h2; rw [h1, h2]

theorem ctS1_leaky_witness (s₀ : State) :
    ¬ CT_S1 ({ window := 32, specRun := fun s o => o = s.mem.get? 0x2000 } :
        SpecModel (Option (BitVec 8))) [] pubAllExcept2000 (fun _ => True) := by
  intro h
  rcases ct0Full_clean_distinct_secrets s₀ with ⟨s₁, s₂, _, _, _, _, hlow, hne, _⟩
  exact hne (h s₁ s₂ _ _ trivial trivial hlow rfl rfl)

/-! ## 4. CT-T & CT-P Witnesses -/

def ctTGood : TimingEvidence :=
  { testName := "dudect_sample_pass", binarySha256 := "0000", samplesPerClass := 2000000,
    maxAbsTStatMilli := 1200, thresholdMilli := 4500, cpuMask := "0-19",
    ditEnabled := true, rawLogSha256 := "1111" }

def ctTBad : TimingEvidence :=
  { ctTGood with testName := "dudect_sample_fail", maxAbsTStatMilli := 12400 }

theorem ctT_pass_witness : CT_T_Admissible ctTGood := by
  unfold CT_T_Admissible ctTGood; decide

theorem ctT_fail_witness : ¬ CT_T_Admissible ctTBad := by
  unfold CT_T_Admissible ctTBad; decide

theorem ctP_clean_witness :
    CT_P ({ stepLeak := fun _ _ => (0 : Nat) } : PhysLeakModel Nat)
      stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  intro _ _ _ _ _ _ _ _ _; rfl

theorem ctP_leaky_witness (s₀ : State) :
    ¬ CT_P ({ stepLeak := fun s _ => s.mem.get? 0x2000 } : PhysLeakModel (Option (BitVec 8)))
      stepAdv4 [] pubAllExcept2000 (fun _ => True) := by
  intro h
  rcases ct0Full_clean_distinct_secrets s₀ with ⟨s₁, s₂, _, _, _, _, hlow, hne, _⟩
  exact hne (h s₁ s₂ _ _ trivial trivial hlow rfl rfl)

/-! ## 5. FR0 / FR1 (Fault-Free) & FR2 (Single-Fault) Witnesses -/

theorem fr0_pass_witness (pc0 : BitVec 64) :
    FR0 stepAdv4 (fun _ => True) (haltAt4 pc0)
      (fun s t => t.regs._PC = s.regs._PC + 4#64)
      (fun s t => t.regs._PC = s.regs._PC + 4#64) :=
  fun _ _ _ _ _ _ hacc => hacc

theorem fr0_fail_witness (s₀ : State) :
    ¬ FR0 stepAdv4 (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ _ => True) (fun _ _ => False) := by
  intro h
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact h 1 s₀ t₀ _ trivial hr trivial

theorem fr1_pass_witness (pc0 : BitVec 64) :
    FR1 stepAdv4 (fun _ => True) (haltAt4 pc0)
      (fun s t => t.regs._PC = s.regs._PC + 4#64)
      (fun _ _ => True) (fun _ _ => True)
      (fun s t => t.regs._PC = s.regs._PC + 4#64) :=
  ⟨fr0_pass_witness pc0, fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem fr1_fail_witness (s₀ : State) :
    ¬ FR1 stepAdv4 (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) (fun _ _ => True) := by
  intro h
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  exact (h.2 1 s₀ t₀ _ trivial hr trivial).1

/-- Fault step for `skipInsn`: leaves state unchanged (`t = s`). -/
def fstepSkip : FaultStepRel := fun _ s t => t = s

/-- Clean FR2 witness: if `aborted t` holds whenever PC did not reach `pc0 + 4`,
    then skipping 1 instruction aborts cleanly instead of returning a wrong output. -/
theorem fr2_pass_witness (pc0 : BitVec 64) :
    FR2 stepAdv4 fstepSkip (fun _ => True) (haltAt4 pc0)
      (fun t => t.regs._PC ≠ pc0 + 4#64) (fun t t₀ => t.regs._PC = t₀.regs._PC) := by
  intro _ _ _ t₀ t _ _ hr₀ _
  by_cases h : t.regs._PC = pc0 + 4#64
  · right; exact h.trans (runToHalt_halted hr₀).symm
  · left; exact h

/-- Failing FR2 witness: without abort on skipped check (`aborted := False`),
    a single `skipInsn` fault produces `t.regs._PC = s₀.regs._PC ≠ s₀.regs._PC + 4`. -/
theorem fr2_fail_witness (s₀ : State) :
    ¬ FR2 stepAdv4 fstepSkip (fun _ => True) (haltAt4 s₀.regs._PC)
      (fun _ => False) (fun t t₀ => t.regs._PC = t₀.regs._PC) := by
  intro hfr2
  let t₀ : State := { s₀ with regs := { s₀.regs with _PC := s₀.regs._PC + 4#64 } }
  have hr₀ : RunToHalt stepAdv4 (haltAt4 s₀.regs._PC) 1 s₀ t₀ [gradeCycleObs s₀ t₀] :=
    RunToHalt.step (pc_ne_add4_all s₀.regs._PC) rfl (RunToHalt.done rfl)
  let sched : FaultSchedule 1 := ⟨[⟨0, .skipInsn⟩], Nat.le_refl 1⟩
  have hfr : FaultedRun stepAdv4 fstepSkip sched.events 1 s₀ s₀ :=
    FaultedRun.fault rfl (FaultedRun.zero [] s₀)
  rcases hfr2 sched 1 s₀ t₀ s₀ _ trivial hr₀ hfr with hab | heq
  · exact hab
  · exact pc_ne_add4_all s₀.regs._PC heq

end IsaWitness.Std.Grades.Witnesses
