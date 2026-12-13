module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-!
# Top-level frames for `AArch64_TranslateAddress`

`FrameOk` / `RegsFrameOk` for the pieces of `AArch64_TranslateAddress` outside the stage-1 walk: the
oracle draws,
`NoFault`, the TLB context of `AArch64_GetTranslationStartInfo` (EL1&0 and EL2&0), and the `DetH` of
the
configuration queries the top level reads (translation regime, RME, debug, security state).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem FrameOk.undefGPCF (l : ChoiceLabel) : FrameOk (undefined_GPCFRecord l ()) := by
  unfold undefined_GPCFRecord; frame_tac
theorem FrameOk.unkAccD : FrameOk (__UNKNOWN_AccessDescriptor ()) := by
  unfold __UNKNOWN_AccessDescriptor; frame_tac
theorem FrameOk.undefTGx (l : ChoiceLabel) : FrameOk (undefined_TGx l ()) := by
  unfold undefined_TGx; frame_tac

theorem FrameOk.getS : FrameOk (get : SailM (SequentialState Regs oracleChoiceSource)) := fun t =>
  ⟨t, t, rfl, Frame.refl t⟩
theorem FrameOk.pureV {α : Type} (v : α) : FrameOk (pure v : SailM α) := fun t =>
    ⟨v, t, rfl, Frame.refl t⟩

theorem FrameOk.iteF {α : Type} {c : Prop} [Decidable c] {a b : SailM α} (ha : FrameOk a) (hb :
    FrameOk b) :
    FrameOk (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem FrameOk.iteT {α : Type} {c : Prop} [Decidable c] {a b : SailM α} (hc : c) (ha : FrameOk a) :
    FrameOk (if c then a else b) := by rw [if_pos hc]; exact ha
theorem FrameOk.iteE {α : Type} {c : Prop} [Decidable c] {a b : SailM α} (hc : ¬c) (hb : FrameOk b)
    :
    FrameOk (if c then a else b) := by rw [if_neg hc]; exact hb

theorem FrameOk.feat (f : Feature) : FrameOk (IsFeatureImplemented f) := fun t =>
  ⟨_, t, Exception.isFeatureImplemented_run f t, Frame.refl t⟩

section KitFrame
open IsaWitness.Std.Regime
theorem frame_bump (n : Nat) (s : State) : Frame s (bumpState n s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem elK_frame (el : BitVec 2) (sec : Bool) (s : State) : Frame s (elK el sec s).2 := by
  unfold elK; dsimp only; repeat' split
  all_goals first | exact Frame.refl _ | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem isSecureBelowEL3_frame (s : State) : Frame s (isSecureBelowEL3 s).2 := by
  unfold isSecureBelowEL3; repeat' split
  all_goals first | exact Frame.refl _ | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem elUsing_frame (el : BitVec 2) (s : State) : Frame s (elUsing el s).2 :=
  Frame.trans (isSecureBelowEL3_frame s) (Frame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (elK_frame
      _ _ _))

theorem isSecureEL2Enabled_frame (s : State) : Frame s (isSecureEL2Enabled s).2 := by
  unfold isSecureEL2Enabled; dsimp only; repeat' split
  all_goals first | exact Frame.refl _ | exact elUsing_frame _ _

theorem el2Enabled_frame (s : State) : Frame s (el2Enabled s).2 := by
  unfold el2Enabled; repeat' split
  all_goals first | exact Frame.refl _ | exact frame_bump _ _
                  | exact Frame.trans (frame_bump _ _) (isSecureEL2Enabled_frame _)

theorem FrameOk.el2En : FrameOk (EL2Enabled ()) := fun t =>
    ⟨_, _, el2Enabled_run t, el2Enabled_frame t⟩
theorem FrameOk.elUsing (el : BitVec 2) (h : el ≠ EL0) : FrameOk (ELUsingAArch32 el) := fun t =>
  ⟨_, _, elUsing_run el t h, elUsing_frame el t⟩
theorem FrameOk.haveEL (el : BitVec 2) : FrameOk (HaveEL el) := fun t =>
    ⟨_, _, haveEL_run el t, Frame.refl t⟩
theorem FrameOk.haveA64 : FrameOk (HaveAArch64 ()) := fun t =>
    ⟨_, _, haveAArch64_run t, Frame.refl t⟩
end KitFrame

macro "frame_tac2" : tactic => `(tactic| repeat (first
  | with_reducible exact FrameOk.occ _ | with_reducible exact FrameOk.undefTLBC _
  | with_reducible exact FrameOk.undefFR _ | with_reducible exact FrameOk.undefAD _
  | with_reducible exact FrameOk.undefBool _ | with_reducible exact FrameOk.undefBvAt _ _
  | with_reducible exact FrameOk.undefGPCF _ | with_reducible exact FrameOk.unkAccD
  | with_reducible exact FrameOk.undefTGx _ | with_reducible exact FrameOk.getS
  | with_reducible exact FrameOk.pureV _ | with_reducible exact FrameOk.feat _
  | with_reducible exact FrameOk.el2En | with_reducible exact FrameOk.elUsing _ (by decide)
  | with_reducible exact FrameOk.haveEL _ | with_reducible exact FrameOk.haveA64
  | (refine FrameOk.ofQuiet ?_; quiet_tac; done) | refine FrameOk.map _ ?_
  | refine FrameOk.iteT (by decide) ?_ | refine FrameOk.iteE (by decide) ?_
  | refine FrameOk.iteF ?_ ?_
  | refine FrameOk.bind ?_ (fun _ => ?_)))

theorem RegsFrameOk.bindR {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} (hx :
    RegsFrameOk x s0)
    (hf : ∀ a, RegsFrameOk (f a) s0) : RegsFrameOk (x >>= f) s0 := fun t ht => by
  obtain ⟨a, t1, h1, f1⟩ := hx t ht
  obtain ⟨b, t2, h2, f2⟩ := hf a t1 (f1.1.trans ht)
  exact ⟨b, t2, by simp only [Bind.bind, EStateM.bind, h1, h2], f1.trans f2⟩
theorem RegsFrameOk.mapR {α β : Type} {x : SailM α} (g : α → β) {s0 : State} (hx : RegsFrameOk x s0)
    :
    RegsFrameOk (g <$> x) s0 := fun t ht => by
  obtain ⟨a, t1, h1, f1⟩ := hx t ht
  exact ⟨g a, t1, by simp only [Functor.map, EStateM.map, h1], f1⟩
theorem RegsFrameOk.iteR {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {s0 : State} (ha :
    RegsFrameOk a s0)
    (hb : RegsFrameOk b s0) : RegsFrameOk (if c then a else b) s0 := by
  split
  · exact ha
  · exact hb
theorem RegsFrameOk.ofEvalTo {α : Type} {m : SailM α} {s0 : State} {v : α} (h : EvalTo m s0 v) :
    RegsFrameOk m s0 :=
  fun t ht => let ⟨u, h1, g⟩ := h t ht; ⟨v, u, h1, g⟩

theorem css_det (s0 : State) : DetH (CurrentSecurityState ()) (CurrentSecurityState ()) s0 (fun a
    b => a = b) := by
  unfold CurrentSecurityState; det_tac

macro "frame_atom" : tactic => `(tactic| first
  | with_reducible exact FrameOk.occ _ | with_reducible exact FrameOk.undefTLBC _
  | with_reducible exact FrameOk.undefFR _ | with_reducible exact FrameOk.undefAD _
  | with_reducible exact FrameOk.undefBool _ | with_reducible exact FrameOk.undefBvAt _ _
  | with_reducible exact FrameOk.undefGPCF _ | with_reducible exact FrameOk.unkAccD
  | with_reducible exact FrameOk.undefTGx _ | with_reducible exact FrameOk.getS
  | with_reducible exact FrameOk.pureV _ | with_reducible exact FrameOk.feat _
  | with_reducible exact FrameOk.el2En | with_reducible exact FrameOk.elUsing _ (by decide)
  | with_reducible exact FrameOk.haveEL _ | with_reducible exact FrameOk.haveA64)

/-- One step of `frame_tac2` lifted to `RegsFrameOk _ s0`; hypotheses in context serve as extra
  atoms. -/
macro "rframe_step" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine RegsFrameOk.ofFrameOk ?_; frame_atom)
  | (refine RegsFrameOk.ofFrameOk ?_; refine FrameOk.ofQuiet ?_; quiet_tac; done)
  | refine RegsFrameOk.mapR _ ?_
  | (rw [if_pos (by decide)]) | (rw [if_neg (by decide)])
  | refine RegsFrameOk.iteR ?_ ?_
  | refine RegsFrameOk.bindR ?_ (fun _ => ?_))

macro "rframe_tac" : tactic => `(tactic| repeat rframe_step)

theorem gpcNoFault_frame : FrameOk (GPCNoFault ()) := by unfold GPCNoFault; frame_tac2

theorem noFault1_frame (acc : AccessDescriptor) : FrameOk (NoFault__1 acc) := by
  unfold NoFault__1; frame_tac2

theorem vmid_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) :
    RegsFrameOk (VMID_read ()) s0 := by
  unfold VMID_read; rframe_tac

theorem ttbr0el1_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) :
    RegsFrameOk (TTBR0_EL1_read ()) s0 := by
  unfold TTBR0_EL1_read; rframe_tac

theorem ttbr1el1_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) :
    RegsFrameOk (TTBR1_EL1_read ()) s0 := by
  unfold TTBR1_EL1_read; rframe_tac

theorem tlbEL10_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) (ss :
    SecurityState)
    (va : BitVec 64) (tg : TGx) : RegsFrameOk (AArch64_TLBContextEL10 ss va tg) s0 := by
  have h1 := vmid_ok s0 hcss; have h2 := ttbr0el1_ok s0 hcss; have h3 := ttbr1el1_ok s0 hcss
  unfold AArch64_TLBContextEL10; rframe_tac

theorem tlbEL20_ok (s0 : State) (ss : SecurityState) (va : BitVec 64) (tg : TGx) :
    RegsFrameOk (AArch64_TLBContextEL20 ss va tg) s0 := by
  unfold AArch64_TLBContextEL20; rframe_tac

theorem s1tlb_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) (r : Regime)
    (hr : isV1Regime r = true) (ss : SecurityState) (va : BitVec 64) (tg : TGx) :
    RegsFrameOk (AArch64_GetS1TLBContext r ss va tg) s0 := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true]
      at hr <;> unfold AArch64_GetS1TLBContext <;>
    refine RegsFrameOk.bindR (by rframe_tac) (fun _ => ?_)
  · exact RegsFrameOk.bindR (tlbEL20_ok s0 _ _ _) (fun _ => by rframe_tac)
  · exact RegsFrameOk.bindR (tlbEL10_ok s0 hcss _ _ _) (fun _ => by rframe_tac)

theorem startInfo_ok (s0 : State) (hcss : RegsFrameOk (CurrentSecurityState ()) s0) (r : Regime)
    (hr : isV1Regime r = true) (ss : SecurityState) (acc : AccessDescriptor) (va : BitVec 64) (size
        : Int) :
    RegsFrameOk (AArch64_GetTranslationStartInfo r ss acc va size) s0 := by
  have h := s1tlb_ok s0 hcss r hr
  unfold AArch64_GetTranslationStartInfo
  refine RegsFrameOk.bindR (by rframe_tac) (fun _ => ?_)
  exact RegsFrameOk.bindR (h _ _ _) (fun _ => RegsFrameOk.ofFrameOk (FrameOk.pureV _))

theorem regime0_det (s0 : State) : DetH (TranslationRegime EL0) (TranslationRegime EL0) s0 (fun a
    b => a = b) := by
  unfold TranslationRegime; det_tac

theorem rme_det (s0 : State) : DetH (HaveRME ()) (HaveRME ()) s0 (fun a b => a = b) := by
  unfold HaveRME; det_tac

theorem gde_det (s0 : State) :
    DetH (AArch64_GenerateDebugExceptions ()) (AArch64_GenerateDebugExceptions ()) s0 (fun a b =>
        a = b) := by
  unfold AArch64_GenerateDebugExceptions; det_tac

theorem halt_det (s0 : State) :
    DetH (HaltOnBreakpointOrWatchpoint ()) (HaltOnBreakpointOrWatchpoint ()) s0 (fun a b => a = b)
        := by
  unfold HaltOnBreakpointOrWatchpoint; det_tac

end IsaWitness.Std.Translate.Proof
