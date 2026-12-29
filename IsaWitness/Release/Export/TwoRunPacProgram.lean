/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkPacKeeps
public import IsaWitness.Release.Export.TwoRunWalkPacSteps
public import IsaWitness.Release.Export.SveV1ClosedFacts

/-! PACIASP and AUTIASP update the link and scratch registers on a normal return.
An authentication exception leaves user mode. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.PacVectors
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.ModelIface.Step.Pac (Ends NotTrapped ends_bind same_rc tail_off)
open IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.Walk.Pac
  (agree_before execW_scratch link_read rc_back restore_rc skip_run test_false test_true)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp canon_transfer case_transfer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- `m` ends normally and changes only the scratch registers, or it ends in an exception above user mode. -/
def EndsOrUp (t : State) (m : SailM (BitVec 64)) (s : State) : Prop :=
  (∃ v, Ends t m s v) ∨ ∃ u, m s = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2

private theorem tail_any {t s : State} {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {body : SailM (BitVec 64)}
    (on : EndsOrUp t body s) (h : SameS t s) : EndsOrUp t (keyedTail k2 k3 x en false false body) s := by
  by_cases e : en = 0#1
  · exact .inl ⟨x, tail_off (fun c => absurd e c) (fun _ => rfl) h⟩
  · rcases on with ⟨v, o⟩ | ⟨u, r, k⟩
    · exact .inl ⟨v, tail_off (fun _ => o) (fun c => absurd c e) h⟩
    · refine .inr ⟨u, ?_, k⟩
      rw [← r]
      have : (en == 0#1) = false := beq_eq_false_iff_ne.2 e
      simp only [keyedTail, this, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]

private theorem bind_any {t s u : State} {α : Type} {m : SailM α} {f : α → SailM (BitVec 64)} {v : α} (h : m s = .ok v u)
    (k : EndsOrUp t (f v) u) : EndsOrUp t (m >>= f) s := by
  rcases k with ⟨p, k⟩ | ⟨z, r, k⟩
  · exact .inl ⟨p, ends_bind h k⟩
  · exact .inr ⟨z, by simp only [Bind.bind, EStateM.bind, h]; exact r, k⟩

private theorem rc_self (z : State) : RcSame z z :=
  ⟨by generalize z.regs = r; cases r; rfl, rfl, rfl⟩

private theorem pacia_any {sX t : State} (cfg : ReadyBtiStep.ExecutionConfig t.regs) (free : NotTrapped t.regs)
    (hB : DataMemoryBacked sX) (hE : ∀ s, SameS t s → ExecW sX s) (hM : PacMtxOK t.regs) (p y : BitVec 64) :
    EndsOrUp t ((PacOp.add .ia p y).run) t := by
  change EndsOrUp t (AddPACIA p y) t
  rw [split_AddPACIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1299 1300 1301 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  refine bind_any r (tail_any ?_ h)
  obtain ⟨v, u, go, k⟩ := addPAC_rcFramed p y _ _ hB (hE s h) (h1 ▸ hM)
  exact .inl ⟨v, u, go, same_rc h k⟩

private theorem autia_any {sX t : State} (cfg : ReadyBtiStep.ExecutionConfig t.regs) (free : NotTrapped t.regs)
    (hB : DataMemoryBacked sX) (hE : ∀ s, RcSame t s → ExecW sX s) (hM : PacMtxOK t.regs) (x y : BitVec 64) :
    EndsOrUp t ((PacOp.auth .ia x y false).run) t := by
  change EndsOrUp t (AuthIA x y false) t
  rw [split_AuthIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1323 1324 1325 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  refine bind_any r (tail_any ?_ h)
  rcases auth_rcFramed (E := fun u => u.regs.PSTATE.EL ≠ 0#2) x y _ _ _ _ hB (hE s (same_rc h (rc_self s))) (h1 ▸ hM)
    (fun t1 a b c code => by
      have e := hE t1 (same_rc h ⟨a, b, c⟩)
      obtain ⟨el, _, _, u, hel, -, -, -, -, go, isEl, -⟩ :=
        IsaWitness.ModelIface.Step.S3Undef.pacFail_take t1 e.1 e.2.1.1.1 e.2.1.1.2.1 e.2.1.2 code
      exact ⟨u, go, by rw [isEl]; rcases hel with k | k | k <;> rw [k] <;> decide⟩) with ⟨v, u, go, k⟩ | ⟨u, go, k⟩
  · exact .inl ⟨v, u, go, same_rc h k⟩
  · exact .inr ⟨u, go, k⟩

/-- The two calls at the end of decoding, for any link value and modifier. -/
theorem call_any {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w)
    (on : featureAt (seeReset s).regs .FEAT_PAuth = true) (nt : NotTrapped (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn w)
    (k : Int) (b : Bool) {y : State}
    (hy : y.regs = Register.BTypeCompatible.set b (Register.SEE.set k sX.regs))
    (hm : y.mem = sX.mem) (ht : y.tags = sX.tags) (p q : BitVec 64) :
    featureAt y.regs .FEAT_PAuth = true ∧
    EndsOrUp y (PacOp.add .ia p q).run y ∧ EndsOrUp y (PacOp.auth .ia p q false).run y := by
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨_, _, _, B⟩ := r.start
  have I := IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv B.H hre
  have E : ∀ z, RcSame y z → ExecW sX z := by
    rintro z ⟨h1, h2, h3⟩
    refine execW_scratch I.1.1 k b (Register.RC.get z.regs) ?_ (h2.trans hm) (h3.trans ht)
    rw [← hy]
    exact rc_back h1
  have W := E y (rc_self y)
  have U := W.1.1.user
  obtain ⟨_, _, _, _, _, _, _, _, par⟩ := W.2.1.1.1
  have cfg : ReadyBtiStep.ExecutionConfig y.regs :=
    ⟨U.el0, U.aarch64, U.aa64el0, U.noAArch32Above, par⟩
  have A : Agree [.bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3]
      (seeReset s).regs y.regs := by
    rw [hy]
    exact agree_comp (InstrFrame.reachExec_agree (by decide +kernel)
      IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp B.H) hre) (agree_before (by decide +kernel) k b _)
  have f : ∀ x, featureAt y.regs x = featureAt (seeReset s).regs x := fun x => by
    unfold featureAt
    have h : y.regs.FeatureImpl = (seeReset s).regs.FeatureImpl := by rw [hy]; exact I.2.2.2
    rw [h]
  have free : NotTrapped y.regs := by
    have h : Register.HCR_EL2.get y.regs = Register.HCR_EL2.get (seeReset s).regs :=
      (IsaWitness.Std.agree_b64 A .HCR_EL2 (by decide)).symm
    have g : Register.SCR_EL3.get y.regs = Register.SCR_EL3.get (seeReset s).regs :=
      (IsaWitness.Std.agree_b64 A .SCR_EL3 (by decide)).symm
    unfold NotTrapped
    simp only [SimdAccess.el2At, SimdAccess.hasEL2, SimdAccess.hasEL3, SimdAccess.nonSecure,
      SimdAccess.secureEL2, SimdAccess.secureEL2Allowed, Regime.haveEL, f, h, g]
    exact nt
  have M : PacMtxOK y.regs := fun h4 => by
    rw [f] at h4 ⊢
    exact B.H.mte4PAuth2 h4
  exact ⟨(f _).trans on, pacia_any cfg free I.2.1 (fun z h => E z (same_rc h (rc_self z))) M p q,
    autia_any cfg free I.2.1 E M p q⟩

/-- The registers after one of the two instructions. -/
def after (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) (v : BitVec 64) (q : Regs) : Regs :=
  writeX64 30#5 v (Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q)))

theorem agree_after {ls : List Loc}
    (free : ∀ l ∈ ls, ∀ y ∈ [Loc.bInt .SEE, .field .BTypeCompatible, .field .RC], y.overlaps l = false)
    (gpr : ∀ l ∈ ls, ∀ i, (Loc.gpr i).overlaps l = false)
    (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) (v : BitVec 64) (q : Regs) : Agree ls q (after k b a v q) := by
  intro l hl
  have A := @IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
  let r := Register.BTypeCompatible.set b (Register.SEE.set k q)
  have before : Agree [l] q r := fun m hm => by
    rw [List.mem_singleton] at hm; subst hm; exact agree_before free k b q _ hl
  have scratch : Agree [l] r (Register.RC.set a r) :=
    A (restore_rc a _) (fun y hy => free l hl y (by simp at hy; subst hy; simp))
  have link := IsaWitness.Release.Export.SvebM1b.agree_writeX64 (gpr l hl) 30#5 v (Register.RC.set a r)
  exact agree_comp before (agree_comp scratch link) l (by simp)

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg
  IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true
  IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix

private def jumpAllowed (r : Regs) : Bool :=
  BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (LdstKit.sctlr0 r) 35]) == 0#1

theorem prepare_run (P : Prog) (z : State) :
    ∃ y b, (Prepare P).run z = P.run y ∧ y.regs = Register.BTypeCompatible.set b z.regs ∧
      y.mem = z.mem ∧ y.tags = z.tags := by
  by_cases h : z.regs.PSTATE.BTYPE = 3#2
  · let ks := LdstKit.regime0Sites z.regs ++ [667]
    let u := skipState ks (bumpState 1346 z)
    refine ⟨{ u with regs := Register.BTypeCompatible.set (jumpAllowed u.regs) u.regs },
      jumpAllowed z.regs, ?_, ?_, IsaWitness.ModelIface.Step.Pac.skip_mem ks (bumpState 1346 z),
      IsaWitness.ModelIface.Step.Pac.skip_tags ks (bumpState 1346 z)⟩
    · change (Prog.test (fun s => s.regs.PSTATE.BTYPE == 3#2) _ _).run (bumpState 1346 z) = _
      rw [test_true (by show (z.regs.PSTATE.BTYPE == 3#2) = true; rw [h]; rfl)]
      exact IsaWitness.ModelIface.Step.Pac.run_bind (skip_run ks (bumpState 1346 z)) rfl
    · change Register.BTypeCompatible.set (jumpAllowed u.regs) u.regs = _
      unfold u
      rw [IsaWitness.Std.skipState_regs]
      rfl
  · let b := (z.regs.PSTATE.BTYPE == 1#2) || (z.regs.PSTATE.BTYPE == 2#2)
    refine ⟨{ bumpState 1346 z with regs := Register.BTypeCompatible.set b z.regs }, b, ?_, rfl, rfl, rfl⟩
    change (Prog.test (fun s => s.regs.PSTATE.BTYPE == 3#2) _ _).run (bumpState 1346 z) = _
    rw [test_false (by show (z.regs.PSTATE.BTYPE == 3#2) = false; exact beq_eq_false_iff_ne.2 h)]
    rfl

theorem sign_eq {z : State} (on : featureAt z.regs .FEAT_PAuth = true) : (SignProg).run z =
    (Prog.call (fun _ => Call.pac (.add .ia z.regs.gpr[30] z.regs.SP_EL0)) fun w =>
      .setRegs (fun _ => writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done).run z := by
  rw [← link_read]
  refine (show (SignProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output 30#5 30#5 0#5 true
      IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

theorem check_eq {z : State} (on : featureAt z.regs .FEAT_PAuth = true) : (CheckProg).run z =
    (Prog.call (fun _ => Call.pac (.auth .ia z.regs.gpr[30] z.regs.SP_EL0 false)) fun w =>
      .setRegs (fun _ => writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done).run z := by
  rw [← link_read]
  refine (show (CheckProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.System.PacHint.enabled true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp)
    .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

theorem above_transfer {see : Int} (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (w : BitVec 32) (hcf : classifyFormAbove see w = some f) (x : D.Fields) (hx : D.encode x = w)
    (Q : Prog → Prop) (hprog : ∀ c ∈ D.cases, Q (c.prog Rat x))
    (d : DecodedForm fullInventory) (hd : classifyAbove fullInventory see w = some d)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases) : Q (c.prog Rat d.fields) := by
  unfold classifyAbove at hd
  rw [hcf] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i W hinv
    split at hd
    · rename_i hm
      cases hd
      refine canon_transfer I₀ rfl f D hdata W hinv
        (fun F cs enc => Function.Injective enc → ∀ c ∈ cs, ∀ fl : F, enc fl = w → Q (Case.prog c Rat fl)) ?_
        W.spec.encode_inj c hc _ (Classical.choose_spec (W.spec.encode_onto _ hm.1 hm.2))
      intro hinj c0 hc0 fl hfl
      have e : fl = x := hinj (hfl.trans hx.symm)
      subst e
      exact hprog c0 hc0
    · cases hd

def signWord : BitVec 32 := 0xD503233F#32
def checkWord : BitVec 32 := 0xD50323BF#32

local notation "HintIndex" => IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex

theorem first_pass (d : DecodedForm fullInventory) (hd : classify fullInventory signWord = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) (sX : State) :
    ∃ n z, (cs.prog Rat d.fields).run sX = .error (.User (.Error_See n)) z ∧
      z.regs = Register.SEE.set HintIndex sX.regs ∧ z.mem = sX.mem ∧ z.tags = sX.tags := by
  obtain ⟨n, hp⟩ := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.System.Hint.data rfl
    signWord (by decide +kernel) ⟨3#4, 1#3, by decide +kernel⟩ (by decide +kernel)
    (fun p => ∃ n, p = Lead HintIndex [4018] (.raise fun _ => .Error_See n))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨_, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨_, rfl⟩
        · cases hc2)
    d hd cs hc
  rw [hp]
  exact ⟨n, _, rfl, rfl, rfl, rfl⟩

end IsaWitness.Release.Export.PacVectors
end
