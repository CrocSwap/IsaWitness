/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Strip
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacCompute
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Arch.S3PacWpDet
open IsaWitness.Std.Exception.Drive (keeps_occ_draw)

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]


/-! ## `ComputePAC` and the generic body (moved from S3PacKeyed) -/

/-- `AddPACGA`'s body (M0254.lean:838-841). -/
def Returns {α : Type} (m : SailM α) (s : State) : Prop := ∃ v t, m s = .ok v t
theorem returns_pure {α : Type} (v : α) (s : State) : Returns (pure v : SailM α) s := ⟨v, s, rfl⟩
theorem returns_bind {α β : Type} {m : SailM α} {f : α → SailM β} {s : State}
    (h1 : Returns m s) (h2 : ∀ v t, Returns (f v) t) : Returns (m >>= f) s := by
  obtain ⟨v, t, hv⟩ := h1; obtain ⟨w, u, hw⟩ := h2 v t
  exact ⟨w, u, by simp only [bind, EStateM.bind, hv]; exact hw⟩
theorem returns_draw (n w : Nat) (s : State) :
    Returns (do let l ← PreSail.occLabel n; undefined_bitvector_at l w) s := by
  obtain ⟨v, t, hv, -⟩ := keeps_occ_draw n (fun l => undefined_bitvector_at l w) (fun _ _ => ⟨_,
    rfl⟩) s
  exact ⟨v, t, hv⟩

private theorem returns_read {α : Type} (reg : RegisterRef Regs α) (s : State) :
    Returns (readReg reg) s := ⟨_, _, rfl⟩

private theorem returns_write {α : Type} (reg : RegisterRef Regs α) (v : α) (s : State) :
    Returns (writeReg reg v) s := ⟨_, _, rfl⟩

private theorem loop_returns {α : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → α → SailM (ForInStep α))
    (step : ∀ i member v s, Returns (body i member v) s)
    (value : α) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ∀ s, Returns (IntRange.forIn'.loop range body value index aligned) s := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro s
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left member]
    obtain ⟨next, t, ran⟩ := step index member value s
    cases next with
    | done v => exact ⟨v, t, by simp [Bind.bind, EStateM.bind, ran, pure, EStateM.pure]⟩
    | yield v =>
      obtain ⟨out, u, done⟩ := ih v t
      exact ⟨out, u, by simp only [Bind.bind, EStateM.bind, ran]; exact done⟩
  | case2 value index aligned outside =>
    intro s
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
    exact returns_pure value s

private theorem returns_forIn {α : Type} (range : IntRange) (init : α)
    (body : Int → α → SailM (ForInStep α))
    (step : ∀ i v s, Returns (body i v) s) (s : State) :
    Returns (forIn range init body) s := by
  change Returns (IntRange.forIn' range init fun i _ v => body i v) s
  unfold IntRange.forIn'
  exact loop_returns range _ (fun i _ => step i) _ _ _ s

private theorem rotate_returns (value : BitVec 4) (shift : Nat) (s : State) :
    Returns (RotCell value shift) s := by
  unfold RotCell
  first | exact returns_pure _ _ | exact ⟨_, _, rfl⟩

private theorem qarma3Sub_returns (value : BitVec 64) (s : State) : Returns (PACSub1 value) s := by
  unfold PACSub1
  refine returns_bind (returns_draw 1285 64 s) fun seed t => ?_
  refine returns_bind ?_ fun out u => returns_pure out u
  apply returns_forIn
  intro i acc current
  exact returns_pure _ _

private theorem shuffle_returns (value : BitVec 64) (s : State) : Returns (PACCellShuffle value) s
    :=
  by
  unfold PACCellShuffle
  exact returns_bind (returns_draw 1276 64 s) fun _ _ => returns_pure _ _

private theorem invShuffle_returns (value : BitVec 64) (s : State) : Returns
    (PACCellInvShuffle value) s :=
  by
  unfold PACCellInvShuffle
  exact returns_bind (returns_draw 1275 64 s) fun _ _ => returns_pure _ _

private theorem mult_returns (value : BitVec 64) (s : State) : Returns (PACMult value) s := by
  unfold PACMult
  refine returns_bind (returns_draw 1279 4 s) fun _ t0 => ?_
  refine returns_bind (returns_draw 1280 4 t0) fun _ t1 => ?_
  refine returns_bind (returns_draw 1281 4 t1) fun _ t2 => ?_
  refine returns_bind (returns_draw 1282 4 t2) fun _ t3 => ?_
  refine returns_bind (returns_draw 1283 64 t3) fun _ start => ?_
  refine returns_bind ?_ fun out u => returns_pure out.1 u
  refine returns_bind ?_ fun out u => returns_pure out u
  apply returns_forIn
  intro i acc current
  obtain ⟨out, row0, row1, row2, row3⟩ := acc
  repeat (refine returns_bind (rotate_returns _ _ _) fun _ _ => ?_)
  exact returns_pure _ _

private theorem tweakRotate_returns (value : BitVec 4) (s : State) :
    Returns (TweakCellRot value) s := ⟨_, _, rfl⟩

private theorem tweakInvRotate_returns (value : BitVec 4) (s : State) :
    Returns (TweakCellInvRot value) s := ⟨_, _, rfl⟩

private theorem tweak_returns (value : BitVec 64) (s : State) : Returns (TweakShuffle value) s := by
  unfold TweakShuffle
  refine returns_bind (returns_draw 1289 64 s) fun _ t => ?_
  repeat (refine returns_bind (tweakRotate_returns _ _) fun _ _ => ?_)
  exact returns_pure _ _

private theorem tweakInv_returns (value : BitVec 64) (s : State) : Returns (TweakInvShuffle value) s
    :=
  by
  unfold TweakInvShuffle
  refine returns_bind (returns_draw 1287 64 s) fun _ t => ?_
  repeat (refine returns_bind (tweakInvRotate_returns _ _) fun _ _ => ?_)
  exact returns_pure _ _

/-- The measured GB10 authentication algorithm completes for any key and operands.
This proof walks the source's two loops and checks every invoked round operation. -/

def gaBody (x y : BitVec 64) (key : BitVec 128) : SailM (BitVec 64) := do
  let w ← ComputePAC x y (Sail.BitVec.extractLsb key 127 64) (Sail.BitVec.extractLsb key 63 0) true
  pure (Sail.BitVec.extractLsb w 63 32 +++ Zeros (n := 32))

/-- The RC-only frame of a returning run. -/
def RcFramed {α : Type} (m : SailM α) (t : IsaWitness.Std.State) : Prop :=
  ∃ v t', m t = .ok v t' ∧ Register.RC.set (Register.RC.get t.regs) t'.regs = t.regs ∧
    t'.mem = t.mem ∧ t'.tags = t.tags

/-! ### `ComputePAC`: the QARMA5 twin of the QARMA3 pair, and the dispatch -/

/-- A run keeping registers, memory and tags is RC-framed. -/
theorem rcFramed_of_same {α : Type} {m : SailM α} {t : IsaWitness.Std.State}
    (h : ∃ v t', m t = .ok v t' ∧ t'.regs = t.regs ∧ t'.mem = t.mem ∧ t'.tags = t.tags) : RcFramed m
      t := by
  obtain ⟨v, t', hrun, hr, hm, htg⟩ := h
  refine ⟨v, t', hrun, ?_, hm, htg⟩
  rw [hr]; generalize t.regs = r; cases r; rfl

private theorem qarma5Sub_returns (value : BitVec 64) (s : IsaWitness.Std.State) : Returns (PACSub
  value) s := by
  unfold PACSub
  refine returns_bind (returns_draw 1284 64 s) fun seed t => ?_
  refine returns_bind ?_ fun out u => returns_pure out u
  apply returns_forIn
  intro i acc current
  exact returns_pure _ _

private theorem qarma5InvSub_returns (value : BitVec 64) (s : IsaWitness.Std.State) :
    Returns (PACInvSub value) s := by
  unfold PACInvSub
  refine returns_bind (returns_draw 1277 64 s) fun seed t => ?_
  refine returns_bind ?_ fun out u => returns_pure out u
  apply returns_forIn
  intro i acc current
  exact returns_pure _ _

/-- QARMA5 completes for any key and operands (`computePACQARMA3_returns` at `isqarma3 = false`: two
  more round
constants, `PACSub` / `PACInvSub` for `PACSub1`; the loop bound is kept symbolic). -/
theorem computePACQARMA5_returns (data modifier key0 key1 : BitVec 64) (s : IsaWitness.Std.State) :
    ∃ value after, ComputePACQARMA data modifier key0 key1 false s = .ok value after := by
  change Returns (ComputePACQARMA data modifier key0 key1 false) s
  unfold ComputePACQARMA
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine returns_bind (returns_draw 1290 64 s) fun _ t => ?_
  repeat (first
    | refine returns_bind (returns_read Register.RC _) fun _ _ => ?_
    | refine returns_bind (returns_write Register.RC _ _) fun _ _ => ?_)
  -- the QARMA5 round constants 3 and 4, then the iteration count
  refine returns_bind ?_ fun iterations iterState => ?_
  · repeat (first
      | refine returns_bind (returns_read Register.RC _) fun _ _ => ?_
      | refine returns_bind (returns_write Register.RC _ _) fun _ _ => ?_)
    exact returns_pure _ _
  refine returns_bind ?_ fun first firstState => ?_
  · refine returns_bind ?_ fun out u => returns_pure out u
    apply returns_forIn
    intro i acc current
    obtain ⟨roundkey, runningmod, workingval⟩ := acc
    refine returns_bind (returns_read Register.RC current) fun rc next => ?_
    refine returns_bind ?_ fun val middle => ?_
    · split
      · exact returns_bind (shuffle_returns _ _) fun _ _ => mult_returns _ _
      · exact returns_pure _ _
    refine returns_bind (qarma5Sub_returns _ _) fun _ _ => ?_
    refine returns_bind (tweak_returns _ _) fun _ _ => ?_
    exact returns_pure _ _
  · obtain ⟨roundkey, runningmod, workingval⟩ := first
    refine returns_bind (shuffle_returns _ firstState) fun shuffled u1 => ?_
    refine returns_bind (mult_returns shuffled u1) fun mixed u2 => ?_
    refine returns_bind (qarma5Sub_returns mixed u2) fun substituted u3 => ?_
    refine returns_bind (shuffle_returns substituted u3) fun shuffled u4 => ?_
    refine returns_bind (mult_returns shuffled u4) fun mixed u5 => ?_
    refine returns_bind (invShuffle_returns (key1 ^^^ mixed) u5) fun shuffled u6 => ?_
    refine returns_bind (qarma5InvSub_returns shuffled u6) fun substituted u7 => ?_
    refine returns_bind (mult_returns substituted u7) fun mixed u8 => ?_
    refine returns_bind (invShuffle_returns mixed u8) fun shuffled u9 => ?_
    refine returns_bind ?_ fun out u => returns_pure _ u
    refine returns_bind ?_ fun out u => returns_pure out u
    apply returns_forIn
    intro i acc current
    obtain ⟨roundkey, runningmod, workingval⟩ := acc
    refine returns_bind (qarma5InvSub_returns _ _) fun val next => ?_
    refine returns_bind ?_ fun narrowed middle => ?_
    · split
      · exact returns_bind (mult_returns _ _) fun _ _ => invShuffle_returns _ _
      · exact returns_pure _ _
    refine returns_bind (tweakInv_returns _ _) fun _ _ => ?_
    refine returns_bind (returns_read Register.RC _) fun _ _ => ?_
    exact returns_pure _ _

private def withoutRoundConstants5 (s : SequentialState Regs oracleChoiceSource) :=
  (Register.RC.set (Vector.replicate 5 0#64) s.regs, s.mem, s.tags, s.events)

set_option maxHeartbeats 3000000 in
source_success_projection_frame qarma5_controls :
  (fun (data modifier key0 key1 : BitVec 64) => ComputePACQARMA data modifier key0 key1 false)
  using withoutRoundConstants5

/-- QARMA5 changes only `RC` (the `computePACQARMA3_frame` proof). -/
theorem computePACQARMA5_frame (data modifier key0 key1 value : BitVec 64) (s t :
  IsaWitness.Std.State)
    (ran : ComputePACQARMA data modifier key0 key1 false s = .ok value t) :
    (Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) ∧
      t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  have frame := qarma5_controls data modifier key0 key1 s value t ran
  have regs := congrArg (·.1) frame
  have others : t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events :=
    ⟨congrArg (·.2.1) frame, congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩
  refine ⟨?_, others⟩
  change Register.RC.set (Vector.replicate 5 0#64) t.regs =
    Register.RC.set (Vector.replicate 5 0#64) s.regs at regs
  calc
    Register.RC.set (Register.RC.get s.regs) t.regs =
        Register.RC.set (Register.RC.get s.regs) (Register.RC.set (Vector.replicate 5 0#64) t.regs)
          := rfl
    _ = Register.RC.set (Register.RC.get s.regs) (Register.RC.set (Vector.replicate 5 0#64) s.regs)
      :=
      congrArg (Register.RC.set (Register.RC.get s.regs)) regs
    _ = s.regs := by cases s.regs; rfl

/-- Either QARMA variant is RC-framed. -/
theorem computePACQARMA_rcFramed (data modifier key0 key1 : BitVec 64) (q3 : Bool) (t :
  IsaWitness.Std.State) :
    RcFramed (ComputePACQARMA data modifier key0 key1 q3) t := by
  cases q3
  · obtain ⟨v, t', ran⟩ := computePACQARMA5_returns data modifier key0 key1 t
    obtain ⟨hr, hm, htg, _⟩ := computePACQARMA5_frame data modifier key0 key1 v t t' ran
    exact ⟨v, t', ran, hr, hm, htg⟩
  · obtain ⟨v, t', ran⟩ := computePACQARMA3_returns data modifier key0 key1 t
    obtain ⟨hr, hm, htg, _⟩ := computePACQARMA3_frame data modifier key0 key1 v t t' ran
    exact ⟨v, t', ran, hr, hm, htg⟩

/-- A labelled draw keeps the state's registers, memory and tags. -/
theorem rcFramed_draw (site width : Nat) (t : IsaWitness.Std.State) :
    RcFramed (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) t := by
  obtain ⟨v, t', ran, hr, hm, htg, _⟩ := keeps_occ_draw site _ (fun _ _ => ⟨_, rfl⟩) t
  exact rcFramed_of_same ⟨v, t', ran, hr, hm, htg⟩

/-- `ComputePAC` returns with an RC-only frame, for every algorithm choice (no feature premise). -/
theorem computePAC_rcFramed (x y k0 k1 : BitVec 64) (g : Bool) (t : IsaWitness.Std.State) :
    RcFramed (ComputePAC x y k0 k1 g) t := by
  have imp : RcFramed (ComputePACIMPDEF x y k0 k1) t := by
    obtain ⟨v, t', ran, hr, hm, htg, _⟩ := keeps_occ_draw 6
      (fun l => (Sail.BitVec.castWidth <$> undefined_bitvector_at l (Sail.Int.toNatChecked 64) :
        SailM (BitVec 64)))
      (fun _ _ => ⟨_, rfl⟩) t
    exact rcFramed_of_same ⟨v, t', by unfold ComputePACIMPDEF __UNKNOWN_bits; exact ran, hr, hm,
      htg⟩
  have none : RcFramed (do undefined_bitvector_at (← occLabel 1291) 64 : SailM (BitVec 64)) t :=
    rcFramed_draw 1291 64 t
  have q3 := computePACQARMA_rcFramed x y k0 k1 true t
  have q5 := computePACQARMA_rcFramed x y k0 k1 false t
  unfold RcFramed at imp none q3 q5 ⊢
  cases hI : featureAt t.regs .FEAT_PACIMP <;> cases h3 : featureAt t.regs .FEAT_PACQARMA3 <;>
    cases h5 : featureAt t.regs .FEAT_PACQARMA5 <;> cases g <;>
    simp only [ComputePAC, UsePACIMP, UsePACQARMA3, UsePACQARMA5, HavePACIMPAuth, HavePACIMPGeneric,
      HavePACQARMA3Auth, HavePACQARMA3Generic, HavePACQARMA5Auth, HavePACQARMA5Generic, feature_run,
      hI, h3, h5, Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte] at imp none q3 q5 ⊢ <;>
    first | exact imp | exact q3 | exact q5 | exact none

/-- `AddPACGA`'s body is RC-framed. -/
theorem gaBody_rcFramed (x y : BitVec 64) (key : BitVec 128) (t : IsaWitness.Std.State) :
    RcFramed (gaBody x y key) t := by
  obtain ⟨v, t', hrun, hr, hm, htg⟩ :=
    computePAC_rcFramed x y (Sail.BitVec.extractLsb key 127 64) (Sail.BitVec.extractLsb key 63 0)
      true t
  exact ⟨_, t', by simp only [gaBody, Bind.bind, EStateM.bind, hrun, pure, EStateM.pure] <;> rfl,
    hr, hm, htg⟩


/-! ## The MTX premise (decision 133: `S3HypBase.mte4PAuth2`) -/

/-- `FEAT_MTE4 → FEAT_PAuth2`. `EffectiveMTX` returns 1 only with `FEAT_MTE4`, so under this fact an
  `mtx = 1`
pointer layout comes with `FEAT_PAuth2`, which is what the `AddPAC` / `Auth` asserts on that branch
  need. -/
def PacMtxOK (r : Regs) : Prop := featureAt r .FEAT_MTE4 = true → featureAt r .FEAT_PAuth2 = true

theorem pacMtxOK_congr {r r' : Regs} (h : r.FeatureImpl = r'.FeatureImpl) (hm : PacMtxOK r') :
  PacMtxOK r :=
  fun h4 => (featureAt_congr h _).trans (hm ((featureAt_congr h _).symm.trans h4))

theorem pacMtxOK_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (h : PacMtxOK sX.regs) : PacMtxOK u.regs :=
  by
  have hfi : u.regs.FeatureImpl = sX.regs.FeatureImpl := by
    have h1 := congrArg (fun q : Regs => q.FeatureImpl)
      (hI.1.2 (.field .FeatureImpl) (by unfold IsaWitness.Std.Exception.Iesb.entryReadLocs; decide))
    simpa only [Loc.copy] using h1.symm
  exact pacMtxOK_congr hfi h

/-! ## Runs that keep registers (S3PacStrip's `RetP`), with values -/

private theorem retP_mono {α : Type} {m : SailM α} {s : IsaWitness.Std.State} {P Q : α → Prop}
    (h : RetP m s P) (hPQ : ∀ v, P v → Q v) : RetP m s Q := by
  obtain ⟨v, t, hr, ht, hp⟩ := h
  exact ⟨v, t, hr, ht, hPQ v hp⟩

/-- `EffectiveMTX` at EL0 returns 0 without `FEAT_MTE4` (`effectiveMTX_el0` with the value kept). -/
private theorem effectiveMTX_val (address : BitVec 64) (isInstr : Bool) (s : IsaWitness.Std.State)
    (no32 : IsaWitness.Std.Regime.noAArch32Above s.regs) :
    RetP (EffectiveMTX address isInstr EL0) s (fun v => featureAt s.regs .FEAT_MTE4 = false → v =
      0#1) := by
  unfold EffectiveMTX
  refine retP_bindT (retP_draw 741 1 s) fun _ s1 h1 => ?_
  refine retP_bind (P := fun b => b = true)
    ⟨_, _, IsaWitness.Std.Regime.haveEL_run EL0 s1, rfl, rfl⟩ fun _ s2 hb h2 => ?_
  refine retP_assert _ hb ?_
  have h2s : s2.regs = s.regs := h2.trans h1
  refine retP_bind (P := fun r => r ≠ EL0)
    ⟨_, _, IsaWitness.Std.Regime.s1Regime0_run s2, IsaWitness.Std.Regime.s1Regime0_regs s2,
      IsaWitness.Std.Regime.s1Regime0_ne s2⟩ fun r s3 hr h3 => ?_
  have h3s : s3.regs = s.regs := h3.trans h2s
  refine retP_bind (P := fun b => b = false)
    ⟨_, _, IsaWitness.Std.Regime.elUsing_run r s3 hr, IsaWitness.Std.Regime.elUsing_regs r s3,
      IsaWitness.Std.Regime.elUsing_false r s3 (h3s ▸ no32) hr⟩ fun _ s4 hw h4 => ?_
  refine retP_assert _ (by rw [hw]; rfl) ?_
  have h4s : s4.regs = s.regs := h4.trans h3s
  have mte : ∀ t : IsaWitness.Std.State, HaveMTE4Ext () t = .ok (featureAt t.regs .FEAT_MTE4) t :=
    fun t => by simp only [HaveMTE4Ext, feature_run]
  refine retP_bind (P := fun b => featureAt s.regs .FEAT_MTE4 = false → b = true)
    (retP_bind (P := fun a => featureAt s.regs .FEAT_MTE4 = false → a = false)
      ⟨_, _, mte s4, rfl, fun h => by rw [h4s, h]⟩
      fun a _ ha _ => retP_bind (P := fun d => d = !a) (retP_pure _ _ rfl)
        fun d _ hd _ => retP_pure _ _ fun h => by rw [hd, ha h]; rfl) fun w3 s5 hw3 _ => ?_
  have vhe : ∀ t : IsaWitness.Std.State, HaveVirtHostExt () t = .ok (featureAt t.regs .FEAT_VHE) t
    := fun t => by
    simp only [HaveVirtHostExt, feature_run]
  split
  · exact retP_pure _ _ fun _ => rfl
  · rename_i hn
    have hF : featureAt s.regs .FEAT_MTE4 = true := by
      cases hf : featureAt s.regs .FEAT_MTE4
      · exact absurd (hw3 hf) hn
      · rfl
    refine retP_mono (P := fun _ => True) ?_ fun _ _ h => absurd (hF.symm.trans h) (by decide)
    repeat' (first
      | exact retP_pure _ _ trivial
      | exact ⟨_, _, IsaWitness.Std.Regime.elIsInHost0_run _,
          IsaWitness.Std.Regime.elIsInHost0_regs _, trivial⟩
      | refine retP_bindT ⟨_, _, IsaWitness.Std.Regime.elIsInHost0_run _,
          IsaWitness.Std.Regime.elIsInHost0_regs _, trivial⟩ fun _ _ _ => ?_
      | refine retP_bindT ⟨_, _, vhe _, rfl, trivial⟩ fun _ _ _ => ?_
      | refine retP_bindT ⟨_, _, rfl, rfl, trivial⟩ fun _ _ _ => ?_
      | dsimp only
      | refine retP_bindT (retP_bindT ⟨_, _, vhe _, rfl, trivial⟩ fun _ _ _ => ?_) fun _ _ _ => ?_
      | split)

/-! ## Memory / tags frames of the pointer-layout reads (generated from the model source) -/

source_success_projection_frame effTbi_rmt :
  (fun (a : BitVec 64) (i : Bool) (el : BitVec 2) => EffectiveTBI a i el) using
    (fun (s : SequentialState Regs oracleChoiceSource) => (s.regs, s.mem, s.tags))

source_success_projection_frame effMtx_rmt :
  (fun (a : BitVec 64) (i : Bool) (el : BitVec 2) => EffectiveMTX a i el) using
    (fun (s : SequentialState Regs oracleChoiceSource) => (s.regs, s.mem, s.tags))

source_success_projection_frame bottomPAC_rmt :
  (fun (top : BitVec 1) => CalculateBottomPACBit top) using
    (fun (s : SequentialState Regs oracleChoiceSource) => (s.regs, s.mem, s.tags))

source_success_projection_frame ptrRanges_rmt :
  (fun (u : Unit) => PtrHasUpperAndLowerAddRanges u) using
    (fun (s : SequentialState Regs oracleChoiceSource) => (s.regs, s.mem, s.tags))

/-- Same registers, memory and tags. -/
def SameS (s t : IsaWitness.Std.State) : Prop := t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

private theorem sameS_of_rmt {s t : IsaWitness.Std.State} (h : (t.regs, t.mem, t.tags) = (s.regs,
  s.mem, s.tags)) :
    SameS s t :=
  ⟨congrArg (fun p => p.1) h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

private theorem sameS_trans {s t u : IsaWitness.Std.State} (h1 : SameS s t) (h2 : SameS t u) : SameS
  s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ## The RC-only frame relation -/

/-- `t` differs from `s` at most in `RC`. -/
def RcSame (s t : IsaWitness.Std.State) : Prop :=
  Register.RC.set (Register.RC.get s.regs) t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

private theorem rc_set_set (a b : Vector (BitVec 64) 5) (r : Regs) :
    Register.RC.set a (Register.RC.set b r) = Register.RC.set a r := by
  cases r; rfl

private theorem rcSame_of_sameS_rc {s t u : IsaWitness.Std.State} (h1 : SameS s t) (h2 : RcSame t u)
  :
    RcSame s u := by
  obtain ⟨hr, hm, htg⟩ := h1
  obtain ⟨hr', hm', htg'⟩ := h2
  refine ⟨?_, hm'.trans hm, htg'.trans htg⟩
  rw [← hr, hr']

private theorem rcSame_featureAt {s t : IsaWitness.Std.State} (h : RcSame s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f := by
  have h2 := congrArg (fun r : Regs => r.FeatureImpl) h.1
  have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := h2
  exact featureAt_congr h1 f

/-- A run from `s` that returns with an RC-only frame from `s0`, or ends in `ExceptionTaken` at a
  state meeting `E`. -/
private def RcOrTaken (E : IsaWitness.Std.State → Prop) (m : SailM (BitVec 64)) (s0 s :
  IsaWitness.Std.State) : Prop :=
  (∃ v t, m s = .ok v t ∧ RcSame s0 t) ∨ ∃ fin, m s = .error (.User (.Error_ExceptionTaken ())) fin
    ∧ E fin

private theorem rot_bind {α : Type} {E : IsaWitness.Std.State → Prop} {a : SailM α} {tail : α →
  SailM (BitVec 64)}
    {s0 s t : IsaWitness.Std.State} {v : α} (head : a s = .ok v t) (next : RcOrTaken E (tail v) s0
      t) :
    RcOrTaken E (a >>= tail) s0 s := by
  unfold RcOrTaken at next ⊢
  rw [IsaWitness.Std.Regime.bind_okS head]
  exact next

private theorem rot_after {α : Type} {E W : IsaWitness.Std.State → Prop} {a : SailM α}
    {tail : α → SailM (BitVec 64)} {s0 s : IsaWitness.Std.State}
    (head : ∃ v t, a s = .ok v t ∧ W t) (next : ∀ v t, W t → RcOrTaken E (tail v) s0 t) :
    RcOrTaken E (a >>= tail) s0 s := by
  obtain ⟨v, t, h, w⟩ := head
  exact rot_bind h (next v t w)

/-! ## The shared prefix facts -/

/-- `S1TranslationRegime__1 ()` at an EL0 state is `regime0` (EL1, or EL2 under a host), registers
  kept. -/
private theorem s1reg1_run (s : IsaWitness.Std.State) (el0 : s.regs.PSTATE.EL = 0#2)
    (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 =
      true) :
    S1TranslationRegime__1 () s =
      .ok (LdstKit.regime0 s.regs) (skipState (LdstKit.regime0Sites s.regs) s) := by
  unfold S1TranslationRegime__1
  refine (IsaWitness.Std.Regime.bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' :=
    s) rfl).trans ?_
  rw [el0]; exact LdstKit.s1Regime0_run' s h32 h64

/-- `TranslationRegime EL0` returns, registers kept, where `cfgAt` is defined
  (`bottomPACBit_window`'s step). -/
private theorem tr0_ret (va : BitVec 64) (s0 s : IsaWitness.Std.State) (hs : s.regs = s0.regs)
    (hcfg : (cfgAt s0 va).isSome) : RetP (TranslationRegime EL0) s (fun _ => True) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hcfg
  obtain ⟨_, hf⟩ := cfgAt_facts hc
  have hReg : EvalTo (TranslationRegime EL0) s0 c.regime := EvalTo.ofDetH (hWpDet.regime0_det s0)
    hf.regime rfl
  obtain ⟨u, hu, hFu⟩ := hReg s hs
  exact ⟨c.regime, u, hu, hFu.1, trivial⟩

/-- The EL0 facts the walks use, from `ExecW sX t` and `DataMemoryBacked sX`. -/
private structure PacCtx (t : IsaWitness.Std.State) : Prop where
  el0 : t.regs.PSTATE.EL = EL0
  no32 : IsaWitness.Std.Regime.noAArch32Above t.regs
  aa64 : featureAt t.regs .FEAT_AA64EL0 = true
  enc : SecurityEncodingValid t.regs
  ns : NonSecureCycle t.regs
  cfg : ∀ va, (cfgAt t va).isSome

private theorem pacCtx_of {sX t : IsaWitness.Std.State} (hB : DataMemoryBacked sX) (hE : ExecW sX t)
  : PacCtx t := by
  have ready := hE.1
  have user := ready.1.user
  exact ⟨user.el0, user.noAArch32Above, user.aa64el0, user.securityEncoding, ready.2,
    fun va => by rw [hE.2.2.2.2.1]; exact hB.cfg va⟩

/-- The pointer-layout prefix shared by `AddPAC` and `Auth`: TBI, MTX, both reading the EL0 regime;
  registers,
memory and tags kept; MTX = 1 only with `FEAT_PAuth2` under `PacMtxOK`. -/
private theorem tbiMtx_run (x : BitVec 64) (i : Bool) {t s : IsaWitness.Std.State} (C : PacCtx t)
    (hM : PacMtxOK t.regs) (hs : SameS t s) :
    ∃ tb s4, EffectiveTBI x i EL0 s = .ok tb s4 ∧ SameS t s4 ∧
      ∃ mx s5, EffectiveMTX x i EL0 s4 = .ok mx s5 ∧ SameS t s5 ∧
        ((mx == 1#1) = true → featureAt t.regs .FEAT_PAuth2 = true) := by
  have n3 : IsaWitness.Std.Regime.noAArch32Above s.regs := by rw [hs.1]; exact C.no32
  obtain ⟨tb, s4, tbiRan⟩ : ∃ v u, EffectiveTBI x i EL0 s = .ok v u :=
    ⟨_, _, IsaWitness.Std.Regime.effTbi0_run x i s (IsaWitness.Std.Regime.effTbiOk_of s n3)⟩
  have q4 : SameS t s4 := sameS_trans hs (sameS_of_rmt (effTbi_rmt _ _ _ _ _ _ tbiRan))
  have n4 : IsaWitness.Std.Regime.noAArch32Above s4.regs := by rw [q4.1]; exact C.no32
  obtain ⟨mx, s5, mtxRan, -, hmx⟩ := effectiveMTX_val x i s4 n4
  have q5 : SameS t s5 := sameS_trans q4 (sameS_of_rmt (effMtx_rmt _ _ _ _ _ _ mtxRan))
  refine ⟨tb, s4, tbiRan, q4, mx, s5, mtxRan, q5, fun h1 => hM ?_⟩
  cases hf : featureAt t.regs .FEAT_MTE4
  · have h0 := hmx (by rw [q4.1]; exact hf)
    subst h0
    exact absurd h1 (by decide)
  · rfl

/-- The bottom PAC bit at any selected half: in `[16, 52]`, registers, memory and tags kept. -/
private theorem bottom_run (top : BitVec 1) {t s : IsaWitness.Std.State} (C : PacCtx t) (hs : SameS
  t s) :
    ∃ b s6, CalculateBottomPACBit top s = .ok b s6 ∧ SameS t s6 ∧ 16 ≤ b ∧ b ≤ 52 := by
  obtain ⟨b, s6, ran, -, hb⟩ := bottomPACBit_window top t s hs.1 C.el0 C.no32 C.enc C.ns (C.cfg _)
  exact ⟨b, s6, ran, sameS_trans hs (sameS_of_rmt (bottomPAC_rmt _ _ _ _ ran)), hb⟩

/-- The range facts every pointer-slice assert of `AddPAC` / `Auth` needs, for `b ∈ [16, 52]`. -/
private structure BottomOK (b : Int) : Prop where
  notTooHigh : (b ≥b (55 : Int)) = false
  low : ((0 ≤b (b - 1)) && ((b - 1) <b 64)) = true
  mid : ((0 ≤b ((56 : Int) - b - 1)) && (((56 : Int) - b - 1) <b 64)) = true
  wide : ((0 ≤b ((64 : Int) - b - 1)) && (((64 : Int) - b - 1) <b 64)) = true
  patch : ((0 ≤b b) && (b ≤b 54)) = true

private theorem bottomOK_of {b : Int} (h1 : 16 ≤ b) (h2 : b ≤ 52) : BottomOK b where
  notTooHigh := by change decide (55 ≤ b) = false; exact decide_eq_false (by omega)
  low := by
    change (decide (0 ≤ b - 1) && decide (b - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  mid := by
    change (decide (0 ≤ 56 - b - 1) && decide (56 - b - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  wide := by
    change (decide (0 ≤ 64 - b - 1) && decide (64 - b - 1 < 64)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  patch := by
    change (decide (0 ≤ b) && decide (b ≤ 54)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- `ComputePAC` from a `SameS`-state: RC-framed relative to `t`. -/
private theorem compute_rc (x y k0 k1 : BitVec 64) (g : Bool) {t s : IsaWitness.Std.State} (hs :
  SameS t s) :
    ∃ v u, ComputePAC x y k0 k1 g s = .ok v u ∧ RcSame t u := by
  obtain ⟨v, u, hr, h1, h2, h3⟩ := computePAC_rcFramed x y k0 k1 g s
  exact ⟨v, u, hr, rcSame_of_sameS_rc hs ⟨h1, h2, h3⟩⟩

private theorem feat_rc {t u : IsaWitness.Std.State} (hu : RcSame t u) (f : Feature) :
    IsFeatureImplemented f u = .ok (featureAt t.regs f) u := by
  rw [feature_run, rcSame_featureAt hu]

/-! ## `Auth` -/

/-- **`Auth` returns RC-framed, or takes the PAC-failure exception** at an EL0 call state of a
`DataMemoryBacked` run, for any key kind, `is_combined` and algorithm. -/
theorem auth_rcFramed {E : IsaWitness.Std.State → Prop} (x y : BitVec 64) (K : BitVec 128) (data :
  Bool)
    (num : BitVec 1) (comb : Bool) {sX t : IsaWitness.Std.State} (hB : DataMemoryBacked sX) (hE :
      ExecW sX t)
    (hM : PacMtxOK t.regs)
    (fail : ∀ t1, Register.RC.set (Register.RC.get t.regs) t1.regs = t.regs → t1.mem = t.mem →
      t1.tags = t.tags →
      ∀ code, ∃ out, AArch64_PACFailException code t1 = .error (.User (.Error_ExceptionTaken ()))
        out ∧ E out) :
    RcFramed (Auth x y K data num comb) t ∨
      ∃ final, Auth x y K data num comb t = .error (.User (.Error_ExceptionTaken ())) final ∧ E
        final := by
  have C := pacCtx_of hB hE
  suffices h : RcOrTaken E (Auth x y K data num comb) t t by
    rcases h with ⟨v, t', hr, hs⟩ | ⟨fin, hr, hfin⟩
    · exact Or.inl ⟨v, t', hr, hs⟩
    · exact Or.inr ⟨fin, hr, hfin⟩
  have next : ∀ (value : BitVec 64) (u : IsaWitness.Std.State), RcSame t u → ∀ (c : Bool) (code :
    BitVec 2),
      RcOrTaken E ((if c = true then AArch64_PACFailException code else pure ()) >>= fun _ => pure
        value) t u := by
    intro value u hu c code
    cases c
    · exact Or.inl ⟨value, u, rfl, hu⟩
    · obtain ⟨out, err, kept⟩ := fail u hu.1 hu.2.1 hu.2.2 code
      exact Or.inr ⟨out, by simp only [↓reduceIte, bind, EStateM.bind, err], kept⟩
  unfold Auth
  obtain ⟨_, s1, d1, r1, m1, g1, _⟩ := keeps_occ_draw 1293 (fun l => undefined_bitvector_at l 64)
    (fun _ _ => ⟨_, rfl⟩) t
  refine rot_bind d1 ?_
  obtain ⟨_, s2, d2, r2, m2, g2, _⟩ := keeps_occ_draw 1294 (fun l => undefined_bitvector_at l 64)
    (fun _ _ => ⟨_, rfl⟩) s1
  refine rot_bind d2 ?_
  obtain ⟨_, s3, d3, r3, m3, g3, _⟩ := keeps_occ_draw 1295 (fun l => undefined_bitvector_at l 2)
    (fun _ _ => ⟨_, rfl⟩) s2
  refine rot_bind d3 ?_
  have q3 : SameS t s3 := ⟨r3.trans (r2.trans r1), m3.trans (m2.trans m1), g3.trans (g2.trans g1)⟩
  obtain ⟨tb, s4, tbiRan, q4, mx, s5, mtxRan, q5, hmx⟩ := tbiMtx_run x (!data) C hM q3
  refine rot_bind (show readReg Register.PSTATE s3 = .ok t.regs.PSTATE s3 by rw [← q3.1]; rfl) ?_
  refine rot_bind (show EffectiveTBI x (!data) t.regs.PSTATE.EL s3 = .ok tb s4 by rw [C.el0]; exact
    tbiRan) ?_
  refine rot_bind (show readReg Register.PSTATE s4 = .ok t.regs.PSTATE s4 by rw [← q4.1]; rfl) ?_
  refine rot_bind (show EffectiveMTX x (!data) t.regs.PSTATE.EL s4 = .ok mx s5 by rw [C.el0]; exact
    mtxRan) ?_
  obtain ⟨b, s6, botRan, q6, hb1, hb2⟩ := bottom_run (stripHalf x) C q5
  refine rot_bind botRan ?_
  have R := bottomOK_of hb1 hb2
  have fF2 := fun (u : IsaWitness.Std.State) (hu : RcSame t u) => feat_rc hu .FEAT_PAuth2
  have fFC := fun (u : IsaWitness.Std.State) (hu : RcSame t u) => feat_rc hu .FEAT_FPACCOMBINE
  have fFP := fun (u : IsaWitness.Std.State) (hu : RcSame t u) => feat_rc hu .FEAT_FPAC
  cases top : (tb == 1#1) <;> cases mtop : (mx == 1#1) <;>
    simp (config := {decide := true}) only [R.notTooHigh, R.low, R.mid, R.wide, R.patch,
      Bool.and_false,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
        PreSail.assert,
      pure_bind, bind_assoc]
  all_goals
    refine rot_after (compute_rc _ _ _ _ false q6) fun value u hu => ?_
    try simp only [HaveEnhancedPAC2, HaveFPACCombined, HaveFPAC, bind_assoc]
    refine rot_bind (fF2 u hu) ?_
    cases e2 : featureAt t.regs .FEAT_PAuth2
  all_goals
    first
      | exact absurd ((hmx mtop).symm.trans e2) (by decide)
      | skip
  all_goals
    try simp (config := {decide := true}) only [R.patch, Bool.not_true, Bool.not_false,
      Bool.false_eq_true,
      ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind, bind_assoc]
  all_goals
    first
      | exact Or.inl ⟨_, u, rfl, hu⟩
      | skip
  all_goals
    refine rot_bind (fFC u hu) ?_
    cases fc : featureAt t.regs .FEAT_FPACCOMBINE
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine rot_bind (fFP u hu) ?_
      try simp only [pure_bind]
      cases fp : featureAt t.regs .FEAT_FPAC <;>
        try simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
      all_goals first
        | exact Or.inl ⟨_, u, rfl, hu⟩
        | exact next _ u hu _ _
        | (cases comb <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          pure_bind] <;>
            first | exact Or.inl ⟨_, u, rfl, hu⟩ | exact next _ u hu _ _)
    · simp only [↓reduceIte, pure_bind]
      exact next _ u hu _ _

/-! ## `AddPAC` -/

/-- A run from a `SameS t`-state that keeps registers, memory and tags (relative to `t`), with a
  value predicate. -/
private def RetS {α : Type} (m : SailM α) (t s : IsaWitness.Std.State) (P : α → Prop) : Prop :=
  ∃ v u, m s = .ok v u ∧ SameS t u ∧ P v

private theorem retS_bind {α β : Type} {m : SailM α} {f : α → SailM β} {t s : IsaWitness.Std.State}
    {P : α → Prop} {Q : β → Prop} (h : RetS m t s P) (k : ∀ v u, P v → SameS t u → RetS (f v) t u Q)
      :
    RetS (m >>= f) t s Q := by
  obtain ⟨v, u, hr, hu, hp⟩ := h
  obtain ⟨w, u', hr', hu', hq⟩ := k v u hp hu
  exact ⟨w, u', by rw [IsaWitness.Std.Regime.bind_okS hr]; exact hr', hu', hq⟩

private theorem retS_pure {α : Type} {v : α} {t s : IsaWitness.Std.State} {P : α → Prop} (h : SameS
  t s)
    (hp : P v) : RetS (pure v : SailM α) t s P := ⟨v, s, rfl, h, hp⟩

private theorem retS_assert {β : Type} {c : Bool} {msg : String} {f : Unit → SailM β}
    {t s : IsaWitness.Std.State} {Q : β → Prop} (hc : c = true) (k : RetS (f ()) t s Q) :
    RetS (ArmFull.assert c msg >>= f) t s Q := by
  subst hc
  obtain ⟨w, u, h, hu, hq⟩ := k
  exact ⟨w, u, by rw [← h]; rfl, hu, hq⟩

private theorem retS_read {α : Type} (r : RegisterRef Regs α) {t s : IsaWitness.Std.State} (h :
  SameS t s) :
    RetS (readReg r) t s (fun _ => True) := ⟨_, s, rfl, h, trivial⟩

private theorem retS_feat (f : Feature) {t s : IsaWitness.Std.State} (h : SameS t s) :
    RetS (IsFeatureImplemented f) t s (fun _ => True) := ⟨_, s, feature_run f s, h, trivial⟩

private theorem retS_out {α : Type} {m : SailM α} {t s : IsaWitness.Std.State} (h : RetS m t s
  (fun _ => True)) :
    ∃ v u, m s = .ok v u ∧ SameS t u := by
  obtain ⟨v, u, hr, hu, -⟩ := h
  exact ⟨v, u, hr, hu⟩

private theorem skipState_mem3 (ks : List Nat) (s : IsaWitness.Std.State) : (skipState ks s).mem =
  s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_tags3 (ks : List Nat) (s : IsaWitness.Std.State) : (skipState ks s).tags =
  s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem rot_afterV {α : Type} {E : IsaWitness.Std.State → Prop} {a : SailM α}
    {tail : α → SailM (BitVec 64)} {s0 s : IsaWitness.Std.State} {W : α → IsaWitness.Std.State →
      Prop}
    (head : ∃ v t, a s = .ok v t ∧ W v t) (next : ∀ v t, W v t → RcOrTaken E (tail v) s0 t) :
    RcOrTaken E (a >>= tail) s0 s := by
  obtain ⟨v, t, h, w⟩ := head
  exact rot_bind h (next v t w)

private theorem ptrRanges_run {t s : IsaWitness.Std.State} (C : PacCtx t) (hs : SameS t s) :
    ∃ v u, PtrHasUpperAndLowerAddRanges () s = .ok v u ∧ SameS t u := by
  have h : RetP (PtrHasUpperAndLowerAddRanges ()) s (fun _ => True) := by
    unfold PtrHasUpperAndLowerAddRanges
    refine retP_bind (retP_pstate s) fun p s1 hp h1 => ?_
    subst hp
    rw [hs.1, C.el0]
    exact retP_bindT (tr0_ret 0 t s1 (h1.trans hs.1) (C.cfg 0)) fun _ _ _ => retP_pure _ _ trivial
  obtain ⟨v, u, hr, -, -⟩ := h
  exact ⟨v, u, hr, sameS_trans hs (sameS_of_rmt (ptrRanges_rmt _ _ _ _ hr))⟩

private theorem bottom_runV (top : BitVec 1) {t s : IsaWitness.Std.State} (C : PacCtx t) (hs : SameS
  t s) :
    ∃ b s6, CalculateBottomPACBit top s = .ok b s6 ∧ (SameS t s6 ∧ 16 ≤ b ∧ b ≤ 52) := by
  obtain ⟨b, s6, ran, q, h1, h2⟩ := bottom_run top C hs
  exact ⟨b, s6, ran, q, h1, h2⟩

set_option hygiene false in
/-- The common end of `AddPAC`: the `HaveEnhancedPAC2` read and the final pointer assembly (asserts
  in range; the
`assert (! mtx)` branch is dead by `PacMtxOK`). -/
local macro "pac_tail" : tactic => `(tactic| (
  refine rot_bind (feat_rc hu .FEAT_PAuth2) ?_
  cases e2 : featureAt t.regs .FEAT_PAuth2 <;>
  first
    | exact absurd ((hmx mtop).symm.trans e2) (by decide)
    | (try simp (config := {decide := true}) only [R.low, Bool.not_true, Bool.not_false,
      Bool.false_eq_true,
        ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind, bind_assoc]
       exact Or.inl ⟨_, u, rfl, hu⟩)))

/-- **`AddPAC` returns with an RC-only frame** at an EL0 call state of a `DataMemoryBacked` run, for
  either key
kind and any algorithm (`PacMtxOK` for the `mtx = 1` assert). -/
theorem addPAC_rcFramed (x y : BitVec 64) (K : BitVec 128) (data : Bool) {sX t :
  IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hE : ExecW sX t) (hM : PacMtxOK t.regs) : RcFramed (AddPAC x y K
      data) t := by
  have C := pacCtx_of hB hE
  suffices h : RcOrTaken (fun _ => False) (AddPAC x y K data) t t by
    rcases h with ⟨v, t', hr, hs⟩ | ⟨_, _, hf⟩
    · exact ⟨v, t', hr, hs⟩
    · exact hf.elim
  have hreg : LdstKit.regime0 t.regs = EL1 ∨ LdstKit.regime0 t.regs = EL2 := by
    unfold LdstKit.regime0; split <;> simp
  have S1s : ∀ s', SameS t s' →
      RetS (S1TranslationRegime__1 ()) t s' (fun v => v = LdstKit.regime0 t.regs) := fun s' h' => by
    refine ⟨_, _, s1reg1_run s' (by rw [h'.1]; exact C.el0) (by rw [h'.1]; exact C.no32)
      (by rw [h'.1]; exact C.aa64), ⟨?_, ?_, ?_⟩, by rw [h'.1]⟩
    · rw [skipState_regs, h'.1]
    · rw [skipState_mem3, h'.2.1]
    · rw [skipState_tags3, h'.2.2]
  have constRun : ∀ s', SameS t s' → ∃ v u, (HaveEnhancedPAC2 () >>= fun c =>
      if c = true then ConstPACField () else (pure false : SailM Bool)) s' = .ok v u ∧ SameS t u :=
        by
    intro s' h'
    refine retS_out (retS_bind (retS_feat .FEAT_PAuth2 h') fun c u _ hu => ?_)
    split
    · exact retS_feat _ hu
    · exact retS_pure hu trivial
  unfold AddPAC
  obtain ⟨_, s1, d1, r1, m1, g1, _⟩ := keeps_occ_draw 1296 (fun l => undefined_bitvector_at l 64)
    (fun _ _ => ⟨_, rfl⟩) t
  refine rot_bind d1 ?_
  obtain ⟨_, s2, d2, r2, m2, g2, _⟩ := keeps_occ_draw 1297 (fun l => undefined_bitvector_at l 64)
    (fun _ _ => ⟨_, rfl⟩) s1
  refine rot_bind d2 ?_
  obtain ⟨_, s3, d3, r3, m3, g3, _⟩ := keeps_occ_draw 1298 (fun l => undefined_bitvector_at l 1)
    (fun _ _ => ⟨_, rfl⟩) s2
  refine rot_bind d3 ?_
  have q3 : SameS t s3 := ⟨r3.trans (r2.trans r1), m3.trans (m2.trans m1), g3.trans (g2.trans g1)⟩
  obtain ⟨tb, s4, tbiRan, q4, mx, s5, mtxRan, q5, hmx⟩ := tbiMtx_run x (!data) C hM q3
  refine rot_bind (show readReg Register.PSTATE s3 = .ok t.regs.PSTATE s3 by rw [← q3.1]; rfl) ?_
  refine rot_bind (show EffectiveTBI x (!data) t.regs.PSTATE.EL s3 = .ok tb s4 by rw [C.el0]; exact
    tbiRan) ?_
  refine rot_bind (show readReg Register.PSTATE s4 = .ok t.regs.PSTATE s4 by rw [← q4.1]; rfl) ?_
  refine rot_bind (show EffectiveMTX x (!data) t.regs.PSTATE.EL s4 = .ok mx s5 by rw [C.el0]; exact
    mtxRan) ?_
  refine rot_after (ptrRanges_run C q5) fun w4 s6 q6 => ?_
  refine rot_after (W := SameS t) ?_ fun sel s7 q7 => ?_
  · split
    · refine retS_out ?_
      refine retS_bind (P := fun b => b = true)
        (retS_bind (S1s s6 q6) fun r1 s8 hr1 q8 =>
          retS_bind (P := fun c => c = (LdstKit.regime0 t.regs == EL1)) (retS_pure q8 (by rw [hr1]))
            fun c s9 hc q9 => ?_)
        fun w7 s10 hw7 q10 => ?_
      · subst hc
        split
        · exact retS_pure q9 rfl
        · rename_i hne
          refine retS_bind (S1s s9 q9) fun r2 s11 hr2 q11 => retS_pure q11 ?_
          rw [hr2]
          rcases hreg with h | h <;> simp_all
      · subst hw7
        refine retS_assert rfl ?_
        refine retS_bind (S1s s10 q10) fun r3 s12 hr3 q12 => ?_
        subst hr3
        repeat' (first
          | exact retS_pure (by assumption) trivial
          | exact retS_read _ (by assumption)
          | split
          | refine retS_bind (P := fun _ => True) ?_ fun _ _ _ _ => ?_
          | dsimp only)
    · exact ⟨_, _, rfl, q6⟩
  refine rot_after (constRun s7 q7) fun w31 s8 q8 => ?_
  refine rot_afterV (bottom_runV _ C q8) fun b s9 hb => ?_
  obtain ⟨q9, hb1, hb2⟩ := hb
  have R := bottomOK_of hb1 hb2
  cases top : (tb == 1#1) <;> cases mtop : (mx == 1#1) <;>
    simp (config := {decide := true}) only [R.notTooHigh, R.low, R.mid, R.wide, R.patch,
      Bool.and_false,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
        PreSail.assert,
      pure_bind, bind_assoc]
  all_goals
    refine rot_after (compute_rc _ _ _ _ false q9) fun value u hu => ?_
    try simp only [HaveEnhancedPAC, HaveEnhancedPAC2, bind_assoc]
    split
    · try simp only [bind_assoc]
      refine rot_bind (feat_rc hu .FEAT_EPAC) ?_
      cases ep : featureAt t.regs .FEAT_EPAC
      · try simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine rot_bind (feat_rc hu .FEAT_PAuth2) ?_
        try simp only [pure_bind]
        pac_tail
      · try simp only [↓reduceIte, pure_bind]
        pac_tail
    · try simp only [pure_bind]
      pac_tail


end IsaWitness.ModelIface.Step.S3Pac
