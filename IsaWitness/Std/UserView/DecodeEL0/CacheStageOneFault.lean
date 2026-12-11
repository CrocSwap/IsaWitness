/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultFlow
import all IsaWitness.Std.Arch.Translate.Internal.L2.Tail
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

local macro "okE_ignore" : tactic => `(tactic| repeat (first
  | apply OkE.ite
  | refine OkE.bind (p := fun _ _ => True) ?_ (fun _ _ _ => ?_)
  | exact OkE.pure trivial
  | exact OkE.lift (fun _ _ _ => trivial)))

private theorem s1Tail_fault (va : BitVec 64) (acc : AccessDescriptor) (wp : S1TTWParams)
    (vals : S1Tup) (t : State)
    (tlb : Register.__tlb_enabled.get t.regs = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (noLs64 : acc.ls64 = false)
    (safe : vals.2.2.2.1.statuscode ≠ .Fault_None →
      TranslationFaultShape vals.2.2.2.1 ∧ vals.2.2.2.1.access = acc) :
    OkE (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail .Regime_EL20 va acc wp vals) t
      (fun r _ => HostStageOnePost acc r) (fun r _ => HostStageOnePost acc r) := by
  obtain ⟨da, ipa, desc, f, memDesc, newDesc, a64, aligned, ws⟩ := vals
  have readTlb : readReg Register.__tlb_enabled t = .ok false t := by
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [tlb]
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
  dsimp only at safe ⊢
  refine OkE.bind (p := fun b u => b = false ∧ u = t) ?_ ?_
  · apply OkE.ofRunsE
    refine RunsE.bind (RunsE.lift ⟨false, t, readTlb, ?_⟩)
    refine RunsE.bind (RunsE.pure ?_)
    exact RunsE.pure ⟨rfl, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rename_i bad
      refine OkE.skip fun ad _ => OkE.pure ?_
      exact ⟨fun none => absurd bad (by rw [none]; decide), safe⟩
    · rename_i clean
      have none : f.statuscode = .Fault_None := by
        generalize f.statuscode = code at clean ⊢
        cases code <;> first | rfl | contradiction
      simp only [noFetch, show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl, noLs64,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
      refine OkE.skip fun oa _ => ?_
      refine OkE.bind (p := fun _ _ => True) (by okE_ignore) fun _ _ _ => ?_
      refine OkE.bind (p := fun _ _ => True) (by okE_ignore) fun _ _ _ => ?_
      refine OkE.bind (p := fun ad _ => ad.fault.statuscode = .Fault_None)
        (OkE.ofRunsE (RunsE.lift ((createAddress_run _ _ _ _).mono
          (fun _ _ facts => facts.2.2.2.2)))) ?_
      intro ad _ status
      refine OkE.skip fun _ _ => OkE.pure ?_
      exact ⟨fun _ => by simp only [IsFault, status]; rfl, fun bad => (bad none).elim⟩


/-- The host queries used before stage one starts walking descriptors. -/
def HostStageOneControls (s : State) (va : BitVec 64) (acc : AccessDescriptor) : Prop :=
  EvalTo (AArch64_S1Enabled .Regime_EL20 acc.acctype) s true ∧
  (∀ t, t.regs = s.regs →
    Runs (AArch64_GetS1TTWParams .Regime_EL20 acc.ss va) t (fun wp u =>
      u.regs = t.regs ∧ wp.d128 = 0#1 ∧ wp.ds = 0#1 ∧ wp.txsz = 16#6 ∧ wp.haft = 0#1)) ∧
  (∀ tg : TGx, ∃ lo hi : Int,
    EvalTo (AArch64_S1MinTxSZ .Regime_EL20 0#1 0#1 tg) s lo ∧
    EvalTo (AArch64_MaxTxSZ tg) s hi ∧ lo ≤ 16 ∧ 16 ≤ hi)

private theorem txszFaults_off {s : State} (wp : S1TTWParams) (lo hi : Int)
    (low : EvalTo (AArch64_S1MinTxSZ .Regime_EL20 wp.d128 wp.ds wp.tgx) s lo)
    (high : EvalTo (AArch64_MaxTxSZ wp.tgx) s hi)
    (inLow : lo ≤ (wp.txsz.toNat : Int)) (inHigh : (wp.txsz.toNat : Int) ≤ hi) :
    EvalTo (AArch64_S1TxSZFaults .Regime_EL20 wp) s false := by
  unfold AArch64_S1TxSZFaults
  refine EvalTo.bind low (EvalTo.bind high ?_)
  have notLow : ¬ (wp.txsz.toNat : Int) < lo := by omega
  have notHigh : ¬ hi < (wp.txsz.toNat : Int) := by omega
  simp only [notLow, notHigh, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact EvalTo.pure _

private theorem s1EarlyFault (f : FaultRecord) (acc : AccessDescriptor)
    (access : f.access = acc) (gpc : f.gpcf.gpf = .GPCF_None) (noLs64 : acc.ls64 = false)
    (ad : AddressDescriptor) :
    HostStageOnePost acc (({ f with secondstage := false, s2fs1walk := false, statuscode := .Fault_Translation, level := 0 } : FaultRecord), ad) := by
  constructor
  · intro bad
    cases bad
  · intro _
    exact ⟨⟨.inl rfl, (show (0 : Int) ≤ 0 by decide), (show (0 : Int) ≤ 3 by decide), rfl, gpc, access.symm ▸ noLs64⟩, access⟩

private def StageOnePostWith (acc : AccessDescriptor) (normal : AddressDescriptor → Prop)
    (result : FaultRecord × AddressDescriptor) : Prop :=
  HostStageOnePost acc result ∧ (result.1.statuscode = .Fault_None → normal result.2)

private theorem s1Tail_untagged (va : BitVec 64) (acc : AccessDescriptor) (wp : S1TTWParams)
    (vals : S1Tup) (t : State)
    (tlb : Register.__tlb_enabled.get t.regs = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (noLs64 : acc.ls64 = false)
    (raw : vals.2.2.2.2.2.2.2.2.memattrs.tags ≠ .MemTag_AllocationTagged)
    (safe : vals.2.2.2.1.statuscode ≠ .Fault_None →
      TranslationFaultShape vals.2.2.2.1 ∧ vals.2.2.2.1.access = acc) :
    OkE (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail .Regime_EL20 va acc wp vals) t
      (fun r _ => StageOnePostWith acc (fun ad => ad.memattrs.tags ≠ .MemTag_AllocationTagged) r) (fun r _ => StageOnePostWith acc (fun ad => ad.memattrs.tags ≠ .MemTag_AllocationTagged) r) := by
  obtain ⟨da, ipa, desc, f, memDesc, newDesc, a64, aligned, ws⟩ := vals
  have readTlb : readReg Register.__tlb_enabled t = .ok false t := by
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [tlb]
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
  dsimp only at safe ⊢
  refine OkE.bind (p := fun b u => b = false ∧ u = t) ?_ ?_
  · apply OkE.ofRunsE
    refine RunsE.bind (RunsE.lift ⟨false, t, readTlb, ?_⟩)
    refine RunsE.bind (RunsE.pure ?_)
    exact RunsE.pure ⟨rfl, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rename_i bad
      refine OkE.skip fun ad _ => OkE.pure ?_
      exact ⟨⟨fun none => absurd bad (by rw [none]; decide), safe⟩,
        fun none => absurd bad (by rw [none]; decide)⟩
    · rename_i clean
      have none : f.statuscode = .Fault_None := by
        generalize f.statuscode = code at clean ⊢
        cases code <;> first | rfl | contradiction
      simp only [noFetch, show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl, noLs64,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
      refine OkE.skip fun oa _ => ?_
      refine OkE.bind (p := fun _ _ => True) (by okE_ignore) fun _ _ _ => ?_
      refine OkE.bind (p := fun (attrs : MemoryAttributes) _ => attrs.tags ≠ .MemTag_AllocationTagged) ?_ ?_
      · refine OkE.bind (p := fun _ _ => True) (by okE_ignore) ?_
        intro guard before _
        refine OkE.ite (cond := guard = true) ?_ ?_
        · refine OkE.bind (p := fun (attrs : MemoryAttributes) _ => attrs.tags = .MemTag_Untagged)
            (OkE.ofRunsE (RunsE.lift ((normalNC_run _).mono (fun _ _ facts => facts.2.2.2.1)))) ?_
          intro attrs _ tags
          refine OkE.bind (p := fun _ _ => True) (by okE_ignore) fun b _ _ => OkE.pure ?_
          split
          · intro impossible; cases impossible
          · change attrs.tags ≠ _; rw [tags]; intro impossible; cases impossible
        · exact OkE.pure raw
      · intro attrs _ tags
        refine OkE.bind (p := fun (ad : AddressDescriptor) _ => ad.fault.statuscode = .Fault_None ∧
            ad.memattrs.tags ≠ .MemTag_AllocationTagged)
          (OkE.ofRunsE (RunsE.lift ((createAddress_run _ _ _ _).mono
            (fun _ _ facts => ⟨facts.2.2.2.2, by rw [facts.2.2.2.1]; exact tags⟩)))) ?_
        intro ad _ ⟨status, tags⟩
        refine OkE.skip fun _ _ => OkE.pure ?_
        exact ⟨⟨fun _ => by simp only [IsFault, status]; rfl, fun bad => (bad none).elim⟩, fun _ => tags⟩

private theorem stageOne_post_of_loop (acc : AccessDescriptor) (va : BitVec 64) (aligned : Bool)
    (f : FaultRecord) (s : State) (ctrl : HostStageOneControls s va acc)
    (access : f.access = acc) (gpc : f.gpcf.gpf = .GPCF_None) (noLs64 : acc.ls64 = false)
    (normal : AddressDescriptor → Prop) (wpExtra : S1TTWParams → Prop)
    (params : ∀ t u wp, t.regs = s.regs →
      AArch64_GetS1TTWParams .Regime_EL20 acc.ss va t = .ok wp u → wpExtra wp)
    (walkLoop : ∀ (wp : S1TTWParams) (vals : S1Tup) (t : State), t.regs = s.regs →
      wp.d128 = 0#1 → wp.ds = 0#1 → wp.txsz = 16#6 → wp.haft = 0#1 → wpExtra wp →
      vals.2.2.2.1 = {f with secondstage := false, s2fs1walk := false} →
      OkE (sailUntilFuelM 1048576 s1_loop0_condition vals
        (s1_loop0_body .Regime_EL20 va aligned acc wp wp.txsz.toNat wp.txsz.toNat) >>=
        s1Tail .Regime_EL20 va acc wp) t
        (fun r _ => StageOnePostWith acc normal r) (fun r _ => StageOnePostWith acc normal r)) :
    OkAt (AArch64_S1Translate f .Regime_EL20 va aligned acc) s (fun result _ => StageOnePostWith acc normal result) := by
  have early (ad : AddressDescriptor) : StageOnePostWith acc normal
      ({f with secondstage := false, s2fs1walk := false, statuscode := .Fault_Translation, level := 0}, ad) :=
    ⟨s1EarlyFault f acc access gpc noLs64 ad, fun impossible => by cases impossible⟩
  rw [funext (s1_source f .Regime_EL20 va aligned acc)]
  refine OkE.run ?_
  simp only []
  refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g1 =>
    RunsE.liftFrame (FrameOk.undefAccD _) fun _ _ g2 => g2.1.trans g1.1))) ?_
  intro da t2 g2
  refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ _ g4 => g4.1.trans (g3.1.trans g2)))) ?_
  intro b1 t4 g4
  refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g5 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ _ g6 => g6.1.trans (g5.1.trans g4)))) ?_
  intro b2 t6 g6
  refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g7 =>
    RunsE.liftFrame (FrameOk.undefTLBL _) fun _ _ g8 => g8.1.trans (g7.1.trans g6)))) ?_
  intro _ t8 g8
  refine OkE.bind (p := fun b t => b = true ∧ t.regs = s.regs)
    (OkE.ofRunsE (RunsE.lift (Runs.ofEvalTo ctrl.1 g8
    (fun _ frame => And.intro rfl (frame.1.trans g8))))) ?_
  rintro _ t9 ⟨rfl, g9⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨observed, u, actual, keepRegs, is64, noDs, size16, noHaft⟩ := ctrl.2.1 t9 g9
  refine OkE.bind (p := fun wp t => t.regs = t9.regs ∧ wp.d128 = 0#1 ∧ wp.ds = 0#1 ∧
    wp.txsz = 16#6 ∧ wp.haft = 0#1 ∧ wpExtra wp)
    (OkE.ofRunsE (RunsE.lift ⟨observed, u, actual, keepRegs, is64, noDs, size16, noHaft,
      params t9 u observed g9 actual⟩)) ?_
  rintro wp t10 ⟨g10, d128, ds, txsz, haft, extra⟩
  have g10 := g10.trans g9
  obtain ⟨mn, mx, minRun, maxRun, minLe, maxLe⟩ := ctrl.2.2 wp.tgx
  have minRun : EvalTo (AArch64_S1MinTxSZ .Regime_EL20 wp.d128 wp.ds wp.tgx) s mn := by
    rw [d128, ds]
    exact minRun
  have low : mn ≤ (wp.txsz.toNat : Int) := by rw [txsz]; exact minLe
  have high : (wp.txsz.toNat : Int) ≤ mx := by rw [txsz]; exact maxLe
  refine OkE.bind (p := fun b t => b = mn ∧ t.regs = s.regs)
    (OkE.ofRunsE (RunsE.lift (Runs.ofEvalTo minRun g10
    (fun _ frame => And.intro rfl (frame.1.trans g10))))) ?_
  rintro chosen t11 ⟨got, g11⟩
  subst chosen
  refine OkE.bind (p := fun b t => b = mx ∧ t.regs = s.regs)
    (OkE.ofRunsE (RunsE.lift (Runs.ofEvalTo maxRun g11
    (fun _ frame => And.intro rfl (frame.1.trans g11))))) ?_
  rintro chosen t12 ⟨got, g12⟩
  subst chosen
  refine OkE.bind (p := fun b t => b = false ∧ t.regs = s.regs)
    (OkE.ofRunsE (RunsE.lift (Runs.ofEvalTo (txszFaults_off wp mn mx minRun maxRun low high) g12
    (fun _ frame => And.intro rfl (frame.1.trans g12))))) ?_
  rintro _ t13 ⟨rfl, g13⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [txsz_clamp wp mn mx low high]
  refine OkE.ite ?_ ?_
  · exact OkE.skip fun ad _ => OkE.pure (early ad)
  refine OkE.ite ?_ ?_
  · exact OkE.skip fun ad _ => OkE.pure (early ad)
  have featureCheck : ∀ (feature : Feature) (t : State), IsFeatureImplemented feature t =
      .ok (featureAt t.regs feature) t := IsaWitness.Std.Exception.isFeatureImplemented_run
  refine OkE.bind (p := fun _ t => t = t13) ?_ ?_
  · apply OkE.ofRunsE
    exact RunsE.bind (RunsE.lift ⟨_, t13, featureCheck .FEAT_TME t13, by simp only [pure_bind]; exact RunsE.pure rfl⟩)
  · intro b current eq
    subst current
    refine OkE.ite ?_ ?_
    · exact OkE.skip fun ad _ => OkE.pure (early ad)
    refine OkE.bind (p := fun _ t => t = t13) ?_ ?_
    · apply OkE.ofRunsE
      exact RunsE.bind (RunsE.lift ⟨_, t13, featureCheck .FEAT_SVE t13, by simp only [pure_bind]; exact RunsE.pure rfl⟩)
    · intro b current eq
      subst current
      refine OkE.ite ?_ ?_
      · exact OkE.skip fun ad _ => OkE.pure (early ad)
      refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g14 =>
        RunsE.liftFrame (FrameOk.undefAD _) fun _ _ g15 => g15.1.trans (g14.1.trans g13)))) ?_
      intro ipa t15 g15
      refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g16 =>
        RunsE.liftFrame (FrameOk.undefTTWS _) fun _ _ g17 => g17.1.trans (g16.1.trans g15)))) ?_
      intro ws t17 g17
      refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g18 =>
        RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ g19 => g19.1.trans (g18.1.trans g17)))) ?_
      intro desc t19 g19
      refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g20 =>
        RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ g21 => g21.1.trans (g20.1.trans g19)))) ?_
      intro newDesc t21 g21
      refine OkE.bind (OkE.ofRunsE (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g22 =>
        RunsE.liftFrame (FrameOk.undefBvAt _ _) fun _ _ g23 => g23.1.trans (g22.1.trans g21)))) ?_
      intro memDesc t23 g23
      rw [s1_body_clamp .Regime_EL20 va aligned acc wp mn mx low high]
      exact walkLoop wp (da, ipa, desc, _, memDesc, newDesc, b1, b2, ws) t23 g23 d128 ds txsz haft extra rfl

private theorem stageOne_fault_of_loop (acc : AccessDescriptor) (va : BitVec 64) (aligned : Bool)
    (f : FaultRecord) (s : State) (ctrl : HostStageOneControls s va acc)
    (access : f.access = acc) (gpc : f.gpcf.gpf = .GPCF_None) (noLs64 : acc.ls64 = false)
    (walkLoop : ∀ (wp : S1TTWParams) (vals : S1Tup) (t : State), t.regs = s.regs →
      wp.d128 = 0#1 → wp.ds = 0#1 → wp.txsz = 16#6 → wp.haft = 0#1 →
      vals.2.2.2.1 = {f with secondstage := false, s2fs1walk := false} →
      OkE (sailUntilFuelM 1048576 s1_loop0_condition vals
        (s1_loop0_body .Regime_EL20 va aligned acc wp wp.txsz.toNat wp.txsz.toNat) >>=
        s1Tail .Regime_EL20 va acc wp) t
        (fun r _ => HostStageOnePost acc r) (fun r _ => HostStageOnePost acc r)) :
    OkAt (AArch64_S1Translate f .Regime_EL20 va aligned acc) s (fun result _ => HostStageOnePost acc result) := by
  have result := stageOne_post_of_loop acc va aligned f s ctrl access gpc noLs64
    (fun _ => True) (fun _ => True) (fun _ _ _ _ _ => trivial) (fun wp vals t regs d128 ds txsz haft _ init => by
      have old := walkLoop wp vals t regs d128 ds txsz haft init
      intro r finish actual
      have proof := old r finish actual
      rcases r with (err | thrown) | done
      · exact True.intro
      · exact ⟨proof, fun _ => True.intro⟩
      · exact ⟨proof, fun _ => True.intro⟩)
  intro r t actual
  exact (result r t actual).1


/-- The 64-bit EL20 walk's fault and control postcondition over arbitrary memory and oracle states. -/
def HostWalkReturnedFault : Prop :=
  ∀ (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor) (s t : State),
    Register.__tlb_enabled.get s.regs = false →
    featureAt s.regs .FEAT_RME = false →
    wp.d128 = 0#1 →
    wp.haft = 0#1 →
    0 ≤ AArch64_S1StartLevel wp →
    AArch64_S1StartLevel wp ≤ 3 →
    (f.access = acc ∧ f.secondstage = false ∧ f.gpcf.gpf = .GPCF_None) →
    (f.statuscode = .Fault_None ∨ f.statuscode = .Fault_Translation ∨
      f.statuscode = .Fault_AddressSize ∨ f.statuscode = .Fault_AccessFlag ∨
      f.statuscode = .Fault_Permission ∨ f.statuscode = .Fault_Alignment) →
    ∀ (out : FaultRecord × AddressDescriptor × TTWState × BitVec 64),
      AArch64_S1Walk f wp va .Regime_EL20 acc 64 s = .ok out t →
      (out.1.access = acc ∧ out.1.secondstage = false ∧ out.1.gpcf.gpf = .GPCF_None) ∧
      (0 ≤ out.1.level ∧ out.1.level ≤ 3) ∧
      (out.1.statuscode = .Fault_None ∨ out.1.statuscode = .Fault_Translation ∨
        out.1.statuscode = .Fault_AddressSize ∨ out.1.statuscode = .Fault_AccessFlag ∨
        out.1.statuscode = .Fault_Permission ∨ out.1.statuscode = .Fault_Alignment) ∧
      (Register.__tlb_enabled.get t.regs = false ∧ featureAt t.regs .FEAT_RME = false)

private theorem hostStageOne_fault_of_walk (walkProof : HostWalkReturnedFault) (acc : AccessDescriptor)
    (va : BitVec 64) (aligned : Bool) (f : FaultRecord) (s : State)
    (ctrl : HostStageOneControls s va acc) (off : WalkOff s)
    (access : f.access = acc) (noFault : f.statuscode = .Fault_None) (gpc : f.gpcf.gpf = .GPCF_None)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) (noLs64 : acc.ls64 = false) :
    OkAt (AArch64_S1Translate f .Regime_EL20 va aligned acc) s (fun r _ => HostStageOnePost acc r) := by
  refine stageOne_fault_of_loop acc va aligned f s ctrl access gpc noLs64 ?_
  intro wp vals t regs d128 _ txsz haft seed
  have bounds : FaultLevel (AArch64_S1StartLevel wp) :=
    startLevel_bound wp d128
      (by rw [txsz]; cases wp.tgx <;> decide)
      (by rw [txsz]; cases wp.tgx <;> decide)
  have oneWalk : ∀ input start, WalkOff start → LoopFault acc input →
      OkAt (AArch64_S1Walk input wp va .Regime_EL20 acc 64) start (fun result done =>
        WalkOff done ∧ WalkResult acc result.1) := by
    intro input start controls carry result done actual
    have allowed : input.statuscode = .Fault_None ∨ FaultCode input :=
      carry.2.elim Or.inl (fun h => .inr h.2)
    obtain ⟨fields, level, code, next⟩ :=
      walkProof input wp va acc start done controls.1 controls.2 d128 haft bounds.1 bounds.2
        carry.1 allowed result actual
    exact ⟨next, fields, level, code⟩
  have init : LoopInvariant acc vals t := by
    refine ⟨off.keep (snapRegs regs), ?_⟩
    rw [seed]
    exact ⟨⟨access, rfl, gpc⟩, .inl noFault⟩
  refine OkE.bind (p := LoopInvariant acc) ?_ ?_
  · exact OkE.until (fun (_, _, desc, _, memDesc, newDesc, _, _, _) =>
      (newDesc == desc) || (memDesc == newDesc))
      _ (LoopInvariant acc) _ (s1_loop_fault_step wp acc va aligned noFetch noLs64 d128 oneWalk) _ _ _ init
  · intro ready done result
    exact s1Tail_fault va acc wp ready done result.1.1 noFetch noLs64 (result.2.ready noLs64)

/-- Normal results keep the walk's non-allocation-tagged attribute through the stage-one tail. -/
private theorem hostStageOne_untagged_of_walk (walkProof : HostWalkReturnedFault)
    (acc : AccessDescriptor) (va : BitVec 64) (aligned : Bool) (f : FaultRecord) (s : State)
    (ctrl : HostStageOneControls s va acc) (off : WalkOff s)
    (access : f.access = acc) (noFault : f.statuscode = .Fault_None) (gpc : f.gpcf.gpf = .GPCF_None)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) (noLs64 : acc.ls64 = false)
    (wpExtra : S1TTWParams → Prop)
    (params : ∀ t u wp, t.regs = s.regs →
      AArch64_GetS1TTWParams .Regime_EL20 acc.ss va t = .ok wp u → wpExtra wp)
    (leaf : ∀ (wp : S1TTWParams) (input : FaultRecord) (start done : State)
      (result : FaultRecord × AddressDescriptor × TTWState × BitVec 64),
      wpExtra wp → wp.d128 = 0#1 → wp.ds = 0#1 → wp.haft = 0#1 →
      FaultLevel (AArch64_S1StartLevel wp) → WalkOff start → LoopFault acc input →
      AArch64_S1Walk input wp va .Regime_EL20 acc 64 start = .ok result done →
      result.1.statuscode = .Fault_None → result.2.2.1.memattrs.tags ≠ .MemTag_AllocationTagged) :
    OkAt (AArch64_S1Translate f .Regime_EL20 va aligned acc) s
      (fun r _ => StageOnePostWith acc (fun ad => ad.memattrs.tags ≠ .MemTag_AllocationTagged) r) := by
  refine stageOne_post_of_loop acc va aligned f s ctrl access gpc noLs64
    (fun ad => ad.memattrs.tags ≠ .MemTag_AllocationTagged) wpExtra params ?_
  intro wp vals t regs d128 ds txsz haft extra seed
  have bounds : FaultLevel (AArch64_S1StartLevel wp) :=
    startLevel_bound wp d128
      (by rw [txsz]; cases wp.tgx <;> decide)
      (by rw [txsz]; cases wp.tgx <;> decide)
  have oneWalk : ∀ input start, WalkOff start → LoopFault acc input →
      OkAt (AArch64_S1Walk input wp va .Regime_EL20 acc 64) start (fun result done =>
        WalkOff done ∧ WalkResult acc result.1 ∧
          (result.1.statuscode = .Fault_None → result.2.2.1.memattrs.tags ≠ .MemTag_AllocationTagged)) := by
    intro input start controls carry result done actual
    have allowed : input.statuscode = .Fault_None ∨ FaultCode input :=
      carry.2.elim Or.inl (fun h => .inr h.2)
    obtain ⟨fields, level, code, next⟩ :=
      walkProof input wp va acc start done controls.1 controls.2 d128 haft bounds.1 bounds.2
        carry.1 allowed result actual
    exact ⟨next, ⟨fields, level, code⟩,
      leaf wp input start done result extra d128 ds haft bounds controls carry actual⟩
  have init : LoopInvariant acc vals t := by
    refine ⟨off.keep (snapRegs regs), ?_⟩
    rw [seed]
    exact ⟨⟨access, rfl, gpc⟩, .inl noFault⟩
  have loop := OkE.untilPost (fun (_, _, desc, _, memDesc, newDesc, _, _, _) =>
      (newDesc == desc) || (memDesc == newDesc))
      _ (LoopInvariant acc) (fun v _ => v.2.2.2.2.2.2.2.2.memattrs.tags ≠ .MemTag_AllocationTagged)
      _ (s1_loop_fault_step_with_leaf (fun ws => ws.memattrs.tags ≠ .MemTag_AllocationTagged)
        wp acc va aligned noFetch noLs64 d128 oneWalk) 1048576 vals t init
  refine OkE.bind (p := fun v u => LoopInvariant acc v u ∧
    v.2.2.2.2.2.2.2.2.memattrs.tags ≠ .MemTag_AllocationTagged) ?_ ?_
  · intro result completed actual
    have fact := loop result completed actual
    rcases result with (err | thrown) | ready
    · exact True.intro
    · exact ⟨fact.1, fun none => (fact.2 none).elim⟩
    · exact fact
  · intro ready done result
    exact s1Tail_untagged va acc wp ready done result.1.1.1 noFetch noLs64 result.2
      (result.1.2.ready noLs64)



end IsaWitness.Std.UserView.Decode.CacheWalk
end
