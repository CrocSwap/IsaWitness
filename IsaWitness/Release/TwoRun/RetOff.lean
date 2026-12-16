/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffDefs
public import IsaWitness.ModelIface.Arch.Export.BranchProfOff
public import IsaWitness.Forms.Export
public import IsaWitness.Release.TwoRun.CycleDecRet
public import IsaWitness.Release.TwoRun.CyclePubEnd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg

/-!
# `Release.TwoRun.RetOff`: RET's cycle decode step with profiling off, no profiling premise (M3)

`Forms.TwoRun.ProfilePair` (OPEN) was RET's one profiling premise: the profiling calls two-run
related at a label whose register invariant (`ProfInv`) says nothing about profiling. Here the
label invariant is `ProfOffInv = ProfInv ∧ ProfOffR` (SPE and BRBE off at EL0, a register
predicate that follows from `Debug.Off` plus the BRBE register facts `BrbeOffR`), and the
profiling calls are discharged:
* `pair_quietPB` .. `quietPBForm_decode_pair`: the `QuietP` rules for `QuietPB`, whose profiling
  calls are only `SPEBranch` / `BRBEBranch`, from `BranchProfilePair`.
* `quiet_pairM`: a call that is `Debug.Quiet` in both runs with equal end draw counters pairs
  with itself when nothing public overlaps `CycleAmbient` (the `Lab` form of `quiet_spair`).
* `branchProfilePair_profOff`: `BranchProfilePair` at any label whose invariant implies
  `ProfOffR` and survives `CycleAmbient` changes, with `speReads` and `PMSIDR_EL1` public.
* `sret_decode_pair_off`, `ret_decodeExecute_spair_off`: RET at `⟨pub, pubMem, ProfOffInv⟩`,
  premises as `ret_decodeExecute_spair` minus `ProfilePair`, plus `speReads ⊆ pub`,
  `PMSIDR_EL1 ∈ pub` and `pub` disjoint from `CycleAmbient`.
* `cyclePubP`: `cyclePubE` plus the SPE controls, with the joint cycle-frame conditions.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

section rules
variable {er : Event → Event} [A : Facts]

theorem pair_quietPB {L : Lab} {R W : List Loc}
    (hR : ∀ l ∈ R, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : BranchProfilePair er L) :
    ∀ {p : Prog}, p.Reads R → p.FramesOK → p.Writes W → QuietPB L.inv p →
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
    cases hq with | profile hbr hk'' =>
    refine pair_call (V := Eq) (fun s s' h => ?_)
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
    rw [← hcv s s' (ag h)]
    exact hcall (c s) (hbr s) s s' h
  | raise hev =>
    intro _ _ _
    exact pair_raise (fun s s' h => hev s s' (ag h)) (Lab.Le.refl _)

section quietP
variable {I : Regs → Prop} (hI : ∀ r, I r → ProfInv r)
include hI

omit A hI in
theorem quietPB_profileTarget (target address : BitVec 64)
    (kind : IsaWitness.ModelIface.Model.BranchType) (conditional : Bool) :
    QuietPB I (Impl.Forms.Branch.profileTarget target address kind conditional) :=
  .test (.profile (fun _ => rfl) fun _ =>
      .test (.profile (fun _ => rfl) fun _ => .setRegs .done) (.setRegs .done))
    (.test (.profile (fun _ => rfl) fun _ => .setRegs .done) (.setRegs .done))

omit A hI in
theorem quietPB_branchProg (target : BitVec 64) (kind : IsaWitness.ModelIface.Model.BranchType)
    (conditional : Bool) :
    QuietPB I (Impl.Forms.Branch.branchProg target kind conditional) :=
  .setRegs (.skip (.peek fun _ => quietPB_profileTarget _ _ _ _))

omit A hI in
theorem quietPB_notTaken : QuietPB I Impl.Forms.Branch.Cond.notTaken :=
  .test (.chooseBits fun _ => .profile (fun _ => rfl) fun _ => .done) .done

omit A hI in
theorem quietPB_B (x : BitVec 26) : QuietPB I (Impl.Forms.Branch.B.exec.prog x) :=
  .peek fun _ => quietPB_branchProg _ _ _

omit A hI in
theorem quietPB_BCond (x : Impl.Forms.Branch.BCond.Fields) :
    QuietPB I (Impl.Forms.Branch.BCond.exec.prog x) :=
  .bump (.test (.peek fun _ => quietPB_branchProg _ _ _) quietPB_notTaken)

omit A hI in
theorem quietPB_Compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    QuietPB I (Impl.Forms.Branch.Compare.program z sf rt imm) :=
  .test (.peek fun _ => quietPB_branchProg _ _ _) quietPB_notTaken

omit A hI in
theorem quietPB_BitTest (v b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    QuietPB I (Impl.Forms.Branch.BitTest.program v b5 b40 rt imm) :=
  .test (.peek fun _ => quietPB_branchProg _ _ _) quietPB_notTaken

omit A in
theorem quietPB_BL (x : BitVec 26) : QuietPB I (Impl.Forms.Branch.BL.exec.prog x) :=
  .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.peek fun _ => .setRegs (.peek fun _ => quietPB_branchProg _ _ _)))

omit A in
theorem quietPB_RET (x : Impl.Forms.Branch.RET.Fields) :
    QuietPB I (Impl.Forms.Branch.RET.exec.prog x) :=
  .bump (.peek fun _ => .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.setRegs (quietPB_branchProg _ _ _))))

omit A hI in
theorem quietPB_bumps (ks : List Nat) {p : Prog} (hp : QuietPB I p) :
    QuietPB I (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

omit A in
theorem quietPB_btiCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hE : ∀ x, QuietPB I (E.prog x)) :
    ∀ c ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      QuietPB I (c.prog real x) := by
  intro c hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .setRegs (quietPB_bumps _ (hE x))
  · exact .setRegs (quietPB_bumps _ (.testF (fun s h => profInv_noBti (hI _ h) s rfl) (hE x)))
end quietP


/-- The decoder rule for any inventory form with a public read set whose programs are `QuietPB`,
for any write set `W` its programs keep to. -/
theorem quietPBForm_decode_pair (f : Form) (d : FormData f) (hd : Export.data f = some d)
    {W : List Loc} (hW : d.AllProgs (·.Writes W))
    (hl : d.lawful = false) (hstep : d.Step) {L : Lab}
    (hR : ∀ l ∈ d.reads, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : BranchProfilePair er L)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      QuietPB L.inv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) {s s' : State}
    (hu : UserReady f s) (hu' : UserReady f s') (hs : Low L s s') :
    PairAt er L L (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' :=
  decode_pair d hl hstep (Export.covers f d hd) hctx real x
    (fun c hc => pair_quietPB hR hclosed hinv hcall
      (Export.reads_ok f d hd c hc real x) (Export.framesOk f d hd c hc real x)
      (hW c hc real x) (hq c hc real x))
    pc hu hu' hs


end rules

/-- RET's programs never write `PSTATE.EL`. -/
theorem retWritesP_ok : Impl.Forms.Branch.RET.data.AllProgs (·.Writes retWritesP) := by
  unfold retWritesP
  wk_walk

section discharge
variable {er : Event → Event} [A : Facts]
variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- After a `CycleAmbient`-only change, registers outside `CycleAmbient` agree. -/
theorem agree_of_restoreAmb {r r' : Regs} (h : Footprint.restore CycleAmbient r r' = r) {l : Loc}
    (hl : ∀ w ∈ CycleAmbient, w.overlaps l = false) : Agree [l] r r' := by
  classical
  let g : Regs → Regs := fun q => if q = r then r' else q
  have fr : Footprint.Frames CycleAmbient g := fun q => by
    dsimp only [g]; split
    · next he => subst he; exact h
    · exact ra.restore_self _ q
  have := A.agree_of_frames fr hl r
  simpa only [g, ↓reduceIte] using this

theorem agree_list_of_restoreAmb {r r' : Regs} (h : Footprint.restore CycleAmbient r r' = r)
    {ls : List Loc} (hl : ∀ l ∈ ls, ∀ w ∈ CycleAmbient, w.overlaps l = false) : Agree ls r r' :=
  fun l hm => agree_of_restoreAmb h (hl l hm) l (List.mem_singleton_self l)

/-- `ProfOffInv` survives `CycleAmbient`-only changes. -/
theorem profOffInv_amb {r r' : Regs} (hi : ProfOffInv r)
    (h : Footprint.restore CycleAmbient r r' = r) : ProfOffInv r' := by
  have hb := agree_of_restoreAmb h (l := .pstate .BTYPE) (by decide)
  have hf := agree_of_restoreAmb h (l := .field .FeatureImpl) (by decide)
  have hbt : r.PSTATE.BTYPE = r'.PSTATE.BTYPE :=
    IsaWitness.Std.SimdAccess.agree_pstateField hb .BTYPE (List.mem_singleton_self _)
  have hfe := fun f => Impl.FeatureGate.feature_agree f hf (List.mem_singleton_self _)
  exact ⟨⟨hbt ▸ hi.1.1, (hfe _) ▸ hi.1.2⟩,
    profOffR_agree hi.2 (agree_list_of_restoreAmb h (by decide))⟩

/-- A call that is `Debug.Quiet` in both runs and ends with equal draw counters pairs with
itself at `L` when nothing public overlaps `CycleAmbient` (`quiet_spair` at a `Lab`). -/
theorem quiet_pairM {L : Lab} {x : SailM Unit}
    (hq : ∀ s, L.inv s.regs → Debug.Quiet x s ())
    (hamb : ∀ l ∈ L.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinv : ∀ r r', L.inv r → Footprint.restore CycleAmbient r r' = r → L.inv r')
    (hocc : ∀ s s' t t', Low L s s' → x s = .ok () t → x s' = .ok () t' →
      t.choiceOcc = t'.choiceOcc) :
    PairM er L L L Eq x x := by
  intro s s' h
  obtain ⟨t, e, hm, -, hev, hcs, hr⟩ := hq s h.inv
  obtain ⟨t', e', hm', -, hev', hcs', hr'⟩ := hq s' h.inv'
  unfold PairAt
  rw [e, e']
  refine ⟨rfl, SameObs.nil hev hev', ?_, ?_, hocc s s' t t' h e e', ?_, hinv _ _ h.inv hr,
    hinv _ _ h.inv' hr'⟩
  · intro l hl
    have a := A.agree_trans (A.agree_symm (agree_of_restoreAmb hr (hamb l hl)))
      (A.agree_trans (agree_one h.regs hl) (agree_of_restoreAmb hr' (hamb l hl)))
    exact a l (List.mem_singleton_self l)
  · rw [hcs, hcs']; exact h.choice
  · intro pa hp; rw [hm, hm']; exact h.mem pa hp

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

set_option maxRecDepth 8000 in
/-- The branch profiling calls are two-run related at every label whose invariant implies
`ProfOffR` and survives `CycleAmbient` changes, with `speReads` and `PMSIDR_EL1` public and
nothing public in `CycleAmbient`. -/
theorem branchProfilePair_profOff {L : Lab} (hI : ∀ r, L.inv r → ProfOffR r)
    (hspe : ∀ l ∈ speReads, l ∈ L.pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ L.pub)
    (hamb : ∀ l ∈ L.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinv : ∀ r r', L.inv r → Footprint.restore CycleAmbient r r' = r → L.inv r') :
    BranchProfilePair er L := by
  intro α c hc
  cases c with
  | profile op =>
    cases op with
    | speBranch tg bt cd tk =>
      exact quiet_pairM (fun s h => speBranch_quietR s (hI _ h).1 tg bt cd tk) hamb hinv
        fun s s' t t' h e e' => (speBranch_occ (hI _ h.inv).1 (hI _ h.inv').1
          (fun l hl => h.regs l (hspe l hl)) (IsaWitness.Std.agree_b64 h.regs .PMSIDR_EL1 hpm)
          h.choice h.occ
          tg bt cd tk e e').2
    | brbeBranch bt cd tg =>
      refine quiet_pairM (fun s h => brbeBranch_quietR s (hI _ h).2 bt cd tg) hamb hinv
        fun s s' t t' h e e' => ?_
      have r1 := brbeBranch_run s (hI _ h.inv).2 bt cd tg
      have r2 := brbeBranch_run s' (hI _ h.inv').2 bt cd tg
      change BRBEBranch bt cd tg s = _ at e
      change BRBEBranch bt cd tg s' = _ at e'
      rw [r1] at e; rw [r2] at e'
      cases e; cases e'
      simp only [brbeState, bumpState, h.occ]
    | _ => exact absurd hc Bool.false_ne_true
  | _ => exact absurd hc Bool.false_ne_true


/-- `ProfOffInv` is kept by a register write whose footprint misses `PSTATE.BTYPE`,
`FeatureImpl` and `speReads`. -/
theorem profOffInv_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hb : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (hf : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false)
    (hs : ∀ w ∈ fp, ∀ l ∈ speReads, w.overlaps l = false) {r : Regs} (h : ProfOffInv r) :
    ProfOffInv (g r) :=
  ⟨profInv_frames fr hb hf h.1, profOffR_agree h.2 fun l hl =>
    A.agree_of_frames fr (fun w hw => hs w hw l hl) r l (List.mem_singleton_self l)⟩

/-- RET at `⟨pub, pubMem, ProfOffInv⟩`, any `sinv` kept by RET: the decoder pair with no profiling
premise. -/
theorem sret_decode_pair_off (hstep : Impl.Forms.Branch.RET.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (real : Type) [SailReal real] (x : Impl.Forms.Branch.RET.data.Fields) (pc : Int)
    (hok : ∀ s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady Impl.Forms.Branch.RET.form s)
    (hu' : UserReady Impl.Forms.Branch.RET.form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x)) s s' :=
  have hw : ∀ w ∈ retWritesP, isVlow w = false := by decide
  have hwb : ∀ w ∈ retWritesP,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  have hws : ∀ w ∈ retWritesP, ∀ l ∈ speReads, w.overlaps l = false := by decide
  SPairAt.ofPairAt
    (quietPBForm_decode_pair Impl.Forms.Branch.RET.form Impl.Forms.Branch.RET.data rfl retWritesP_ok
      rfl hstep
      hR (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => profOffInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) (fun w hm => hws w (hsub w hm)) h)
      (branchProfilePair_profOff (L := ⟨pub, pubMem, ProfOffInv⟩) (fun _ h => h.2) hspe hpm hamb
        (fun _ _ h hr => profOffInv_amb h hr))
      (quietPB_btiCases (fun _ h => h.1) _ _ _ (quietPB_RET (fun _ h => h.1)))
      (btiCases_ctx _ _ _ hf) real x pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)

end discharge

section cycle
open IsaWitness.Release.Export.FormsStep.BranchGcs
variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

/-- `Debug.Off`, the BRBE register facts and `ProfInv` give `ProfOffInv`. -/
theorem profOffInv_of_off {s : State} (hoff : Debug.Off s) (hb : BrbeOffR s.regs)
    (hp : ProfInv s.regs) : ProfOffInv s.regs :=
  ⟨hp, profOffR_of_off hoff hb⟩

/-- From RET's profiling-off label to the ALU label. -/
theorem profOff_le_aluLab {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfOffInv s.regs) :
    SLab.Le ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ :=
  SLab.le_invSwap fun s hs => profInv_noBti (h s hs).1

/-- From the ALU label to RET's profiling-off label, when `sinv` gives `ProfOffInv`. -/
theorem aluLab_le_profOff {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfOffInv s.regs) :
    SLab.Le ⟨aluLab pub pubMem, sinv⟩ ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩ :=
  SLab.le_invSwap h

/-- RET: the cycle's decode step at the profiling-off label, public set unchanged, with no
profiling premise (`ret_decodeExecute_spair` without `ProfilePair`). -/
theorem ret_decodeExecute_spair_off {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, sinv s → haltedAt s.regs = false)
    (hready : ∀ s, sinv s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t) :
    SPairM er ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩ ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩
      ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.Branch.RET.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sret_decode_pair_off step_ret hf hvl hR hspe hpm hamb real x pc (hok pc) (herr pc) hu hu' hs

end cycle

section pub
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp midRestFp endFp endReads ssReads)
set_option maxRecDepth 100000

/-- `cyclePubP` meets every public-side condition of `cyclePubE_joint`, and RET's profiling-off
conditions: `speReads` and `PMSIDR_EL1` public. All by `decide`. -/
theorem cyclePubP_joint :
    (∀ l ∈ cyclePubP, (Loc.bBitVec_32 ._EDSCR).overlaps l = false) ∧
    (∀ l ∈ cyclePubP, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false) ∧
    (∀ l ∈ cyclePubP, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ l ∈ cyclePubP, ∀ v ∈ IsaWitness.ModelIface.Step.TwoRun.condFp, v.overlaps l = false) ∧
    (∀ l ∈ cyclePubP, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false) ∧
    (∀ l ∈ cyclePubP, Forms.TwoRun.isVlow l = false) ∧
    (∀ l ∈ cyclePubP, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false) ∧
    (∀ l ∈ endReads, l ∈ cyclePubP) ∧ (∀ l ∈ ssReads, l ∈ cyclePubP) ∧
    Loc.field .ShouldAdvanceSS ∈ cyclePubP ∧ Forms.TwoRun.subclassLoc ∉ cyclePubP ∧
    (∀ l ∈ speReads, l ∈ cyclePubP) ∧ Loc.bBitVec_64 .PMSIDR_EL1 ∈ cyclePubP := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cyclePub_sub_P : ∀ l ∈ cyclePubE, l ∈ cyclePubP := fun l hl =>
  List.mem_append_left _ hl

end pub

end IsaWitness.Release.TwoRun
