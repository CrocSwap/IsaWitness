/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-!
# `AArch64_FullTranslate` for data accesses and instruction fetches

Value-tracking frames (`RegsQ`), `NoFault`, `CreateFaultyAddressDescriptor`, a quiet
`AArch64_CheckDebug`, and
`fullTranslate`: stage 1 (`s1translate`), then the fault descriptor or, stage 2 being out of scope,
the
stage-1 descriptor.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! ## Value-tracking frames -/

theorem RegsQ.bindF {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : β → Prop}
    (hx : RegsFrameOk x s0) (hf : ∀ a, RegsQ (f a) s0 Q) : RegsQ (x >>= f) s0 Q := fun t ht => by
  obtain ⟨a, t1, h1, f1⟩ := hx t ht
  obtain ⟨b, t2, h2, f2, q⟩ := hf a t1 (f1.1.trans ht)
  exact ⟨b, t2, by simp only [Bind.bind, EStateM.bind, h1, h2], f1.trans f2, q⟩

theorem RegsQ.bindQ {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q1 : α → Prop} {Q : β
    → Prop}
    (hx : RegsQ x s0 Q1) (hf : ∀ a, Q1 a → RegsQ (f a) s0 Q) : RegsQ (x >>= f) s0 Q := fun t ht =>
        by
  obtain ⟨a, t1, h1, f1, q1⟩ := hx t ht
  obtain ⟨b, t2, h2, f2, q⟩ := hf a q1 t1 (f1.1.trans ht)
  exact ⟨b, t2, by simp only [Bind.bind, EStateM.bind, h1, h2], f1.trans f2, q⟩

theorem RegsQ.bindE {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {v : α} {Q : β → Prop}
    (hx : EvalTo x s0 v) (hf : RegsQ (f v) s0 Q) : RegsQ (x >>= f) s0 Q := fun t ht => by
  obtain ⟨t1, h1, f1⟩ := hx t ht
  obtain ⟨b, t2, h2, f2, q⟩ := hf t1 (f1.1.trans ht)
  exact ⟨b, t2, by simp only [Bind.bind, EStateM.bind, h1, h2], f1.trans f2, q⟩

theorem RegsQ.pure {α : Type} {v : α} {s0 : State} {Q : α → Prop} (h : Q v) : RegsQ (Pure.pure v :
    SailM α) s0 Q :=
  fun t _ => ⟨v, t, rfl, Frame.refl t, h⟩

theorem RegsQ.ofFrameOk {α : Type} {m : SailM α} {s0 : State} (h : FrameOk m) : RegsQ m s0 (fun _ =>
    True) :=
  fun t _ => let ⟨v, u, h1, f1⟩ := h t; ⟨v, u, h1, f1, trivial⟩

theorem EvalTo.congrV {α : Type} {m : SailM α} {s0 : State} {v w : α} (h : EvalTo m s0 v) (hv : v =
    w) :
    EvalTo m s0 w := hv ▸ h

theorem Runs.regsQ {α : Type} {m : SailM α} {s0 s : State} {Q : α → Prop} (h : RegsQ m s0 Q) (hs :
    s.regs = s0.regs)
    {P : α → State → Prop} (k : ∀ v t, Frame s t → Q v → P v t) : Runs m s P := by
  obtain ⟨v, t, h1, f1, q⟩ := h s hs; exact ⟨v, t, h1, k v t f1 q⟩

theorem Runs.evalTo {α : Type} {m : SailM α} {s0 s : State} {v : α} (h : EvalTo m s0 v) (hs : s.regs
    = s0.regs)
    {P : α → State → Prop} (k : ∀ t, Frame s t → P v t) : Runs m s P := by
  obtain ⟨t, h1, f1⟩ := h s hs; exact ⟨v, t, h1, k t f1⟩

theorem FrameOk.undefSS (l : ChoiceLabel) : FrameOk (undefined_SecurityState l ()) := by
  unfold undefined_SecurityState; frame_tac

theorem gpcNoFault_q (s0 : State) :
    RegsQ (GPCNoFault ()) s0 (fun g => g.gpf = .GPCF_None) := by
  unfold GPCNoFault
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
  exact RegsQ.pure rfl

theorem noFault1_fields_q (acc : AccessDescriptor) (s0 : State) :
    RegsQ (NoFault__1 acc) s0 (fun f =>
      f.statuscode = .Fault_None ∧ f.access = acc ∧ f.secondstage = false ∧ f.gpcf.gpf = .GPCF_None)
          := by
  unfold NoFault__1
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
  refine RegsQ.bindQ (gpcNoFault_q s0) (fun _ field => ?_)
  exact RegsQ.pure ⟨rfl, rfl, rfl, field⟩

theorem noFault1_q (acc : AccessDescriptor) (s0 : State) :
    RegsQ (NoFault__1 acc) s0 (fun f => f.statuscode = Fault.Fault_None ∧ f.access = acc) :=
  fun t ht => by
    obtain ⟨f, u, sourceEq, frame, fields⟩ := noFault1_fields_q acc s0 t ht
    exact ⟨f, u, sourceEq, frame, fields.1, fields.2.1⟩

theorem createFaulty_q (va : BitVec 64) (f : FaultRecord) (s0 : State) :
    RegsQ (CreateFaultyAddressDescriptor va f) s0 (fun ad => ad.fault = f) := by
  unfold CreateFaultyAddressDescriptor
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
  exact RegsQ.pure rfl

/-- `AArch64_CheckDebug` with debug quiet (`InScope.debugQuiet`) returns `NoFault` for the access.
  -/
theorem checkDebug_q {s0 : State} {g : Bool} (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hnv : (acc.acctype == AccessType.AccessType_NV2) = false)
    (hg : EvalTo (AArch64_GenerateDebugExceptions ()) s0 g)
    (hgq : g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s0.regs) = 0#1)
    (hh : EvalTo (HaltOnBreakpointOrWatchpoint ()) s0 false) :
    RegsQ (AArch64_CheckDebug va acc size) s0 (fun f =>
        f.statuscode = Fault.Fault_None ∧ f.access = acc) := by
  unfold AArch64_CheckDebug
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (FrameOk.bind (FrameOk.occ _) (fun _ =>
      FrameOk.undefSS _)))
    (fun _ => ?_)
  refine RegsQ.bindQ (noFault1_q acc s0) (fun f hf => ?_)
  refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
  refine RegsQ.bindE (v := false) ?_ ?_
  · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
    refine EvalTo.bind hg ?_
    cases g
    · exact EvalTo.pure _
    · simp only [Bool.true_eq_false, false_or] at hgq
      exact EvalTo.congrV (EvalTo.bind (EvalTo.readReg _) (EvalTo.pure _)) (by rw [hgq]; rfl)
  refine RegsQ.bindE hh ?_
  exact RegsQ.pure hf

/-! ## FullTranslate -/

theorem regime_v1_cases {r : Regime} (h : isV1Regime r = true) : r = .Regime_EL20 ∨ r = .Regime_EL10
    := by
  cases r <;> simp_all [isV1Regime]

theorem fullTranslate {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts s va
    c wp0)
    {acc : AccessDescriptor} (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD)
    (aligned : Bool) (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc aligned) t (fun ad u =>
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ad ∧ FrameUpd c.ee (leafBase acc R t) u
          evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) := by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  generalize hR : translate c (memOf s) (accessOf acc aligned) va = R
  obtain ⟨e, he, hne⟩ := (F.leafBase acc R).el2
  have hel2 : EvalTo (EL2Enabled ()) (leafBase acc R s) e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans ht)) fun f t3 f3
      hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono (s1translate F rfl I hk aligned f hf.1 t4 (f14.1.trans ht)
      (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨alt, halt, evs, hout, hupd, hacc⟩ := hp
  simp only [hR] at halt hupd hacc
  obtain ⟨fault, ipa⟩ := r
  have hupd' : FrameUpd c.ee (leafBase acc R t) u ([] ++ evs) alt.update :=
    FrameEv.then_upd ((Frame.ev f14).leafBase acc R) hupd
  rw [List.nil_append] at hupd'
  have hu : u.regs = (leafBase acc R s).regs := hupd'.1.trans (leafBase_regs ht)
  unfold S1Out at hout
  split at hout
  · rename_i pa a nG gp ho
    obtain ⟨hn, hag⟩ := hout
    have hfin : ∀ u', Frame u u' → (∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ipa ∧
        FrameUpd c.ee (leafBase acc R t) u' evs alt.update ∧ memAccesses evs = accessesOf R
            alt.update) :=
      fun u' g =>
      ⟨alt, halt, evs, by rw [ho]; exact ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩,
          hupd'.then_frame g, hacc⟩
    have hn' : (fault.statuscode != Fault.Fault_None) = false := by
      simp only at hn; rw [hn]; rfl
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
    refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
    rcases regime_v1_cases F.v1 with hr | hr
    · rw [hr]
      refine Runs.bind (Runs.pure ?_)
      exact Runs.pure (hfin u1 g1)
    · rw [hr]
      have he0 : e = false := by rw [hr] at hne; simpa [isEL10] using hne
      refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
      rw [he0]
      exact Runs.pure (hfin u2 (g1.trans g2))
  · rename_i k l ho
    obtain ⟨hk, hl, ha, stage, gpc⟩ := hout
    simp only at hk hl ha stage gpc
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hk]; cases k <;> rfl
    simp only [hne', ↓reduceIte]
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      ⟨alt, halt, evs, by
        rw [ho]
        exact ⟨had ▸ hk, had ▸ hl, had ▸ (ha.trans hf.2.1),
          had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩, hupd'.then_frame f5, hacc⟩

end IsaWitness.Std.Translate.Proof
