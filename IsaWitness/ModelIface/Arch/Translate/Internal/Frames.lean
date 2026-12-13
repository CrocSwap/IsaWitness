module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 100000

theorem RegsVal.eq_of_runVal {α : Type} {m : SailM α} {s0 s : State} {v v' : α} (h : RegsVal m s0 v)
    (hv : runVal m s = some v') (hs : s.regs = s0.regs) : v = v' := by
  unfold IsaWitness.Std.Translate.runVal at hv; rw [h s hs] at hv; cases hv; rfl

theorem RegsFrameOk.ofFrameOk {α : Type} {m : SailM α} {s0 : State} (h : FrameOk m) : RegsFrameOk m
    s0 :=
  fun t _ => h t

theorem RegsRuns.ofEvalTo {α : Type} {m : SailM α} {s0 : State} {v : α} (h : EvalTo m s0 v) :
    RegsRuns m s0 (· = v) := fun t ht => let ⟨u, h1, g⟩ := h t ht; ⟨v, u, h1, g, rfl⟩

theorem feat_regsVal (f : Feature) (s0 : State) : ∃ v, RegsVal (IsFeatureImplemented f) s0 v := by
  refine ⟨?v, ?_⟩
  rotate_left
  intro t ht
  simp only [IsFeatureImplemented, PreSail.readReg, Bind.bind, EStateM.bind, get, getThe,
      MonadStateOf.get,
    EStateM.get, Pure.pure, EStateM.pure, ht]
  try rfl

theorem ofBool_beq_one (e : BitVec 1) : BitVec.ofBool (e == 1#1) = e := by revert e; decide

theorem s1epd_det (r : Regime) (va : BitVec 64) (s0 : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1EPD r va) (AArch64_S1EPD r va) s0 (fun a b => a = b) := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at h <;> (unfold AArch64_S1EPD; det_tac)

theorem dcache_det (r : Regime) (s0 : State) (h : isV1Regime r = true) :
    DetH (AArch64_S1DCacheEnabled r) (AArch64_S1DCacheEnabled r) s0 (fun a b => a = b) := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true]
      at h <;> (unfold AArch64_S1DCacheEnabled; det_tac)

/-- `frame_tac` with the oracle-draw lemmas tried before `bind` (which would unfold a draw into raw
  state access). -/
macro "frame2_tac" : tactic => `(tactic| repeat (first
  | exact FrameOk.occ _ | exact FrameOk.undefBvAt _ _ | exact FrameOk.undefBool _
  | exact fun t => ⟨_, t, rfl, Frame.refl t⟩
  | (refine FrameOk.ofQuiet ?_; quiet_tac; done) | refine FrameOk.map _ ?_
  | refine FrameOk.bind ?_ (fun _ => ?_)))

/-- The run's walk parameters have `d128 = 0` (from `cfgAt` through `wpProj`). -/
theorem L4Hyp.d128 {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0
    va c wp0 w) :
    w.d128 = 0#1 := by
  have hz := H.facts.zero
  have hp := H.proj
  simp only [wpProj, Prod.mk.injEq] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hz.1.1.1.1.1.1

theorem frames_ok : StFrames := by
  intro s s0 va c wp0 w H
  have hf := H.facts
  have hs := H.regs
  have hv1 := hf.v1
  refine ⟨?epd, ?mecid, ?dc, ?nc, ?amec, ?v56, ?lpa, ?rme, ?unp⟩
  case epd =>
    obtain ⟨e, he, hce⟩ := hf.epd
    rw [hce, ofBool_beq_one]
    exact RegsRuns.ofEvalTo (EvalTo.ofDetH (s1epd_det _ _ _ hv1) he hs)
  case mecid =>
    intro t _
    unfold AArch64_TTWalkMECID
    split
    · exact ⟨_, _, rfl, Frame.refl _⟩
    · exact ⟨_, _, rfl, Frame.refl _⟩
  case dc =>
    intro t ht
    obtain ⟨v, u, h1, g, _⟩ := RegsRuns.ofEvalTo (EvalTo.ofDetH (dcache_det _ _ hv1) hf.dc hs) t ht
    exact ⟨v, u, h1, g, trivial⟩
  case nc =>
    exact RegsFrameOk.ofFrameOk (by unfold NormalNCMemAttr; frame2_tac)
  case amec =>
    intro d t _
    unfold AArch64_S1AMECFault
    simp only [show (PASpace.PAS_NonSecure == PASpace.PAS_Realm) = false from rfl, Bool.and_false,
        Bool.false_and,
      H.d128]
    rfl
  case v56 => exact feat_regsVal _ _
  case lpa =>
    obtain ⟨v, hv⟩ := feat_regsVal Feature.FEAT_LPA s0
    have := hv.eq_of_runVal hf.lpa hs
    subst this
    exact hv
  case rme =>
    obtain ⟨v, hv⟩ := feat_regsVal Feature.FEAT_RME s0
    have := hv.eq_of_runVal hf.rme hs
    subst this
    exact hv
  case unp =>
    revert hv1; cases c.regime <;> decide

end IsaWitness.Std.Translate.Proof
