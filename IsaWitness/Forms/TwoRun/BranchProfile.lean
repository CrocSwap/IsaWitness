/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BranchGcs

/-!
# `Forms.TwoRun.BranchProfile`: branches with SPE/BRBE possibly implemented (D1634)

`ProfInv`: BTYPE clear and FEAT_GCS not implemented; SPE and BRBE may be implemented. Then the
branch programs may reach the profiling calls (`Call.profile`: `SPEBranch`, `BRBEBranch`) and the
not-taken SPE address draw (`Undef.bits 64`). `QuietP` admits exactly these: a `bits` draw is
related outright (`pair_undefBits`: its value is a function of the shared choice state), and the
profiling calls enter through ONE named open premise, `ProfilePair` (`CallsPair` for the kind
`profile`).

`ProfilePair` is OPEN. Its discharge path: a read-dependence (noninterference) fact for
`StatisticalProfilingEnabled`, `BranchRecordAllowed` and their callees (they draw on
register-dependent paths, so the choice counters after the call depend on the registers they
read), then `ProfilePair` for a policy with the profiling control registers public. Measured
estimate (tworun probe, 2026-12-16): 6-10 h of ModelIface work. The `GcsInv` rules
(`BranchGcs`) are the instance for configurations without SPE and BRBE, with no premise.

OPEN (reviewer-2 M7 LOW-1): no step witness yet in a `ProfInv` configuration with SPE/BRBE
implemented. Measured (2026-12-16): BRBE recording off follows from register conditions
(`Debug.branchRecordAllowed_el0`, generic and untouched by the branch's writes), so a BRBE-on
witness is ~1.5-2 h. The only SPE-off fact (`Leak.Split.spe_disabled`) is for one exact register
state, which the branch's writes leave before the call, so an SPE-on witness first needs a generic
SPE-disabled fact (ModelIface, est 2-4 h).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- OPEN premise: the profiling calls are two-run related at `L`.

Locations it needs public (syntactic over-approximation from the model source: the registers read
by `SPEBranch__1`, `BRBEBranch` and their callees to depth 4, exception paths excluded; to be
confirmed by the reads-frame). If any is secret, `ProfilePair` can fail.
* SPE: `PMSCR_EL1`, `PMSCR_EL2`, `PMSIDR_EL1`, `PMBLIMITR_EL1`, `PMBSR_EL1`, `MDCR_EL2`,
  `MDCR_EL3`, `HCR_EL2`, `SCR_EL3`, `SCR`, `PSTATE`, `FeatureImpl`, and the sample state
  `SPESampleAddress`, `SPESampleAddressValid`, `SPESampleEvents`, `SPESampleInFlight`,
  `SPESamplePreviousBranchAddress`, `SPESamplePreviousBranchAddressValid`, `SPESampleSubclass`.
* BRBE: `BRBCR_EL1`, `BRBCR_EL2`, `BRBFCR_EL1`, `BRBIDR0_EL1`, `NUM_BRBE_RECORDS`, the record
  banks `Records_INF`, `Records_SRC`, `Records_TGT`, `__last_branch_valid`, `_PC`, `TSTATE`,
  `CTR_EL0`, `SDCR`, the timestamp and cycle sources `__cycle_count`, `__last_cycle_count`, the
  PMU state `PMCR_EL0`, `PMCCFILTR_EL0`, `PMCNTENSET_EL0`, `PMEVTYPER_EL0`, `_PMEVTYPER`,
  `PMICFILTR_EL0`, `PMICNTR_EL0`, `PMOVSCLR_EL0`, `PMOVSSET_EL0`, `PMUEventAccumulator`,
  `NUM_PMU_COUNTERS`, and the implementation parameters `__supported_pa_size`,
  `__block_bbm_implemented`, `__max_implemented_sveveclen`, `__max_implemented_smeveclen`,
  `__has_sve_extended_bf16`.
The cycle and PMU counters are the reason a timing-dependent value could break the pair: a claim
using these rules on an SPE/BRBE configuration must keep them public (or disable recording at
EL0, which the discharge would then use instead). -/
@[expose] def ProfilePair (er : Event → Event) (L : Lab) : Prop := CallsPair er [.profile] L

/-- BTYPE clear and FEAT_GCS not implemented (SPE and BRBE unconstrained). -/
@[expose] def ProfInv (r : Regs) : Prop := r.PSTATE.BTYPE = 0#2 ∧ featureAt r .FEAT_GCS = false

theorem profInv_noBti {r : Regs} (h : ProfInv r) : NoBti r := by
  intro s hs
  subst hs
  simp [btiFault, h.1]

/-- `Quiet`, plus `bits` draws and profiling calls. -/
inductive QuietP (I : Regs → Prop) : Prog → Prop where
  | done : QuietP I .done
  | setRegs {g fp k} : QuietP I k → QuietP I (.setRegs g fp k)
  | bump {site k} : QuietP I k → QuietP I (.bump site k)
  | skip {ks k} : QuietP I k → QuietP I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, QuietP I (k v)) → QuietP I (.peek f k)
  | test {c t e} : QuietP I t → QuietP I e → QuietP I (.test c t e)
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → QuietP I e →
      QuietP I (.test c t e)
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → QuietP I t →
      QuietP I (.test c t e)
  | raise {e} : QuietP I (.raise e)
  | chooseBits {site n k} : (∀ v, QuietP I (k v)) → QuietP I (.choose site (.bits n) k)
  | profile {α} {c : State → Call α} {k} : (∀ s, (c s).kind = .profile) →
      (∀ v, QuietP I (k v)) → QuietP I (.call c k)

variable {er : Event → Event}

/-- A `bits` draw from low states gives the same value and leaves the states unchanged. -/
theorem pair_undefBits {Le L : Lab} (n : Nat) (l : ChoiceLabel) {s s' : State}
    (h : Low L s s') :
    PairAt er Le L Eq ((Undef.bits n).run l : SailM (BitVec n)) ((Undef.bits n).run l) s s' := by
  have hc := h.choice
  refine ⟨?_, SameObs.nil rfl rfl, h⟩
  clear h
  cases s; cases s'
  cases hc
  rfl

variable [A : Facts]

theorem pair_quietP {L : Lab} {R W : List Loc}
    (hR : ∀ l ∈ R, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : ProfilePair er L) :
    ∀ {p : Prog}, p.Reads R → p.FramesOK → p.Writes W → QuietP L.inv p →
      ProgPair er L L L p p := by
  have ag : ∀ {s s' : State}, Low L s s' → Agree R s.regs s'.regs :=
    fun h l hl => h.regs l (hR l hl)
  intro p hr
  induction hr with
  | done => intro _ _ _; exact pair_done (Lab.Le.refl _)
  | @setRegs g fp k hg _ ih =>
    intro hf hw hq
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    cases hq with | setRegs hk'' =>
    refine pair_setRegs (low_setRegs_pub fr fr
      (fun s s' h => hg s s' s.regs s'.regs (ag h) (ag h)) (fun l hl => ?_) (fun _ h => h)
      (fun s h => hinv _ _ (fr s) hsub _ h) (fun s h => hinv _ _ (fr s) hsub _ h))
      (ih hk hk' hk'')
    by_cases ho : ∃ w ∈ fp, w.overlaps l = true
    · obtain ⟨w, hw, hov⟩ := ho
      left
      rw [← hclosed l hl w (hsub w hw) hov]
      exact hw
    · right
      refine ⟨hl, fun w hw => ?_⟩
      cases h : w.overlaps l
      · rfl
      · exact absurd ⟨w, hw, h⟩ ho
  | bump _ ih =>
    intro hf hw hq
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    cases hq with | bump hk'' =>
    exact pair_bump (ih hk hk' hk'')
  | skip hks _ ih =>
    intro hf hw hq
    cases hf with | skip hk =>
    cases hw with | skip hk' =>
    cases hq with | skip hk'' =>
    exact pair_skip (fun s s' h => hks _ _ (ag h)) (ih hk hk' hk'')
  | peek hfv _ ih =>
    intro hf hw hq
    cases hf with | peek hk =>
    cases hw with | peek hk' =>
    cases hq with | peek hk'' =>
    exact pair_peek (V := Eq) (fun s s' h => hfv _ _ (ag h))
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
  | choose _ ih =>
    intro hf hw hq
    cases hf with | choose hk =>
    cases hw with | choose hk' =>
    cases hq with
    | chooseBits hk'' =>
      exact pair_choose (fun l s s' h => pair_undefBits _ l h)
        (fun v => ih v (hk v) (hk' v) (hk'' v))
  | @test c t e hcv _ _ iht ihe =>
    intro hf hw hq
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    cases hq with
    | test hqt hqe =>
      exact pair_test (fun s s' h => hcv s s' (ag h)) (iht hft hwt hqt) (ihe hfe hwe hqe)
    | testF hc hqe => exact pair_test_false hc hc (ihe hfe hwe hqe)
    | testT hc hqt =>
      intro s s' h
      show PairAt er L L _ (if c s then t.run else e.run) (if c s' then t.run else e.run) s s'
      rw [hc s h.inv, hc s' h.inv']
      exact iht hft hwt hqt s s' h
  | @call α c k hcv _ ih =>
    intro hf hw hq
    cases hf with | call hk =>
    cases hw with | call hk' =>
    cases hq with | profile hkind hk'' =>
    refine pair_call (V := Eq) (fun s s' h => ?_)
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
    rw [← hcv s s' (ag h)]
    exact hcall (c s) (by rw [hkind s]; exact List.mem_singleton_self _) s s' h
  | raise hev =>
    intro _ _ _
    exact pair_raise (fun s s' h => hev s s' (ag h)) (Lab.Le.refl _)

section quietP
variable {I : Regs → Prop} (hI : ∀ r, I r → ProfInv r)
include hI

omit A hI in
theorem quietP_profileTarget (target address : BitVec 64) (kind : Model.BranchType)
    (conditional : Bool) : QuietP I (Forms.Branch.profileTarget target address kind conditional) :=
  .test (.profile (fun _ => rfl) fun _ =>
      .test (.profile (fun _ => rfl) fun _ => .setRegs .done) (.setRegs .done))
    (.test (.profile (fun _ => rfl) fun _ => .setRegs .done) (.setRegs .done))

omit A hI in
theorem quietP_branchProg (target : BitVec 64) (kind : Model.BranchType) (conditional : Bool) :
    QuietP I (Forms.Branch.branchProg target kind conditional) :=
  .setRegs (.skip (.peek fun _ => quietP_profileTarget _ _ _ _))

omit A hI in
theorem quietP_notTaken : QuietP I Forms.Branch.Cond.notTaken :=
  .test (.chooseBits fun _ => .profile (fun _ => rfl) fun _ => .done) .done

omit A hI in
theorem quietP_B (x : BitVec 26) : QuietP I (Forms.Branch.B.exec.prog x) :=
  .peek fun _ => quietP_branchProg _ _ _

omit A hI in
theorem quietP_BCond (x : Forms.Branch.BCond.Fields) :
    QuietP I (Forms.Branch.BCond.exec.prog x) :=
  .bump (.test (.peek fun _ => quietP_branchProg _ _ _) quietP_notTaken)

omit A hI in
theorem quietP_Compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    QuietP I (Forms.Branch.Compare.program z sf rt imm) :=
  .test (.peek fun _ => quietP_branchProg _ _ _) quietP_notTaken

omit A hI in
theorem quietP_BitTest (v b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    QuietP I (Forms.Branch.BitTest.program v b5 b40 rt imm) :=
  .test (.peek fun _ => quietP_branchProg _ _ _) quietP_notTaken

omit A in
theorem quietP_BL (x : BitVec 26) : QuietP I (Forms.Branch.BL.exec.prog x) :=
  .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.peek fun _ => .setRegs (.peek fun _ => quietP_branchProg _ _ _)))

omit A in
theorem quietP_RET (x : Forms.Branch.RET.Fields) : QuietP I (Forms.Branch.RET.exec.prog x) :=
  .bump (.peek fun _ => .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.setRegs (quietP_branchProg _ _ _))))

omit A hI in
theorem quietP_bumps (ks : List Nat) {p : Prog} (hp : QuietP I p) :
    QuietP I (BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

omit A in
theorem quietP_btiCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hE : ∀ x, QuietP I (E.prog x)) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      QuietP I (c.prog real x) := by
  intro c hc real _ x
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .setRegs (quietP_bumps _ (hE x))
  · exact .setRegs (quietP_bumps _ (.testF (fun s h => profInv_noBti (hI _ h) s rfl) (hE x)))
end quietP

/-- `ProfInv` depends only on `PSTATE.BTYPE` and `FeatureImpl`. -/
theorem profInv_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hb : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (hf : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false) {r : Regs} (h : ProfInv r) :
    ProfInv (g r) := by
  have eb := A.agree_of_frames fr hb r
  have ef := A.agree_of_frames fr hf r
  have hbt : r.PSTATE.BTYPE = (g r).PSTATE.BTYPE := by
    have := congrArg (fun q : Regs => q.PSTATE.BTYPE) (eb _ (List.mem_singleton_self _))
    simpa [Loc.copy, PField.set, PField.get] using this
  have hfe := fun f => FeatureGate.feature_agree f ef (List.mem_singleton_self _)
  exact ⟨hbt ▸ h.1, (hfe _) ▸ h.2⟩

/-- The decoder rule for any inventory form with a public read set whose programs are `QuietP`. -/
theorem quietPForm_decode_pair (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) {L : Lab}
    (hR : ∀ l ∈ d.reads, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ d.writes, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ d.writes) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : ProfilePair er L)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      QuietP L.inv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) {s s' : State}
    (hu : UserReady f s) (hu' : UserReady f s') (hs : Low L s s') :
    PairAt er L L (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' :=
  decode_pair d hl hstep (Export.covers f d hd) hctx real x
    (fun c hc => pair_quietP hR hclosed hinv hcall
      (Export.reads_ok f d hd c hc real x) (Export.framesOk f d hd c hc real x)
      (Export.writes_ok f d hd c hc real x) (hq c hc real x))
    pc hu hu' hs

end IsaWitness.Forms.TwoRun
