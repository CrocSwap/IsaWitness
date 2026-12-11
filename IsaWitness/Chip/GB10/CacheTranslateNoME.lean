/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheQueryNoME
public import IsaWitness.Std.UserView.UserView.El0ReleaseQueries
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheTranslateAddress
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFull
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Translate (runVal)

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option Elab.async false

private theorem checkDebug_cache_run (s : State) (phase : CycleExecReady s)
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (nv : (acc.acctype == .AccessType_NV2) = false) :
    Runs (AArch64_CheckDebug va acc size) s (fun f t => Frame s t ∧ f.statuscode = .Fault_None) := by
  obtain ⟨pre, noRme, el3, ns⟩ := (cycleExecReady_iff s).1 phase
  have here : security0 s.regs = .SS_NonSecure := by
    simp [security0, noRme, el3]
    exact ns
  obtain ⟨⟨g, gen, mask⟩, halt⟩ := el0_scope_debug pre.user pre.off noRme here
  have genEval := EvalTo.ofDetH (gde_det s) gen rfl
  have haltEval := EvalTo.ofDetH (halt_det s) halt rfl
  exact Runs.regsQ (checkDebug_q va acc size nv genEval mask haltEval) rfl
    (fun _ _ frame q => ⟨frame, q.1⟩)

private theorem fullTranslate_runs_of_noME (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State) (safe : NoME (AArch64_FullTranslate va acc aligned) s) :
    Runs (AArch64_FullTranslate va acc aligned) s (fun _ t => walkSnapshot t = walkSnapshot s) := by
  cases h : AArch64_FullTranslate va acc aligned s with
  | ok ad t =>
    have frame := fullTranslate_snapshot va acc aligned s
    exact ⟨ad, t, h, by simpa only [h, stateOf] using frame⟩
  | error err t =>
    obtain ⟨architectural, isUser⟩ := noME_iff.1 safe _ _ h
    subst err
    exact (fullTranslate_noUser va acc aligned s architectural t h).elim

/-- The actual EL0 outer translator is model-error-free whenever FullTranslate is
model-error-free at the recorded start-translation state. The preceding setup
preserves registers and memory, and the remaining queries are discharged here. -/
theorem translateAddress_noME_of_full (s : State) (phase : CycleExecReady s)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (nv : (acc.acctype == .AccessType_NV2) = false) (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (full : ∀ t, t.regs = s.regs → t.mem = s.mem → NoME (AArch64_FullTranslate va acc aligned) t) :
    NoME (AArch64_TranslateAddress va acc aligned size) s := by
  suffices total : Runs (AArch64_TranslateAddress va acc aligned size) s (fun _ _ => True) by
    obtain ⟨_, _, actual, _⟩ := total
    exact noME_of_ok actual
  have hreg : EvalTo (TranslationRegime acc.el) s .Regime_EL20 := by
    rw [el]
    exact EvalTo.ofDetH (regime0_det s) host rfl
  have idle := ((cycleExecReady_iff s).1 phase).1.off.speIdle
  unfold AArch64_TranslateAddress
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
  simp only [idle, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsFrameOk (startInfo_ok s (cssFrame s phase) .Regime_EL20 rfl _ _ _ _)
    (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
  refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
  have pre := Frame.trans f1 (Frame.trans f2 f3)
  have regs4 := e4.1.trans pre.1
  have mem4 := e4.2.1.trans pre.2.1
  refine Runs.bind (Runs.mono (fullTranslate_runs_of_noME va acc aligned t4 (full t4 regs4 mem4))
      fun ad t5 frame => ?_)
  have afterWalk := frame.trans (congrArg (Footprint.restore walkWrites default) regs4)
  have phase5 := execReady_of_snapshot phase afterWalk
  refine Runs.bind (Runs.mono (P := fun _ t => t.regs = t5.regs) ?_ ?_)
  · split
    · exact Runs.bind ((checkDebug_cache_run t5 phase5 va acc size nv).mono (fun _ _ frame => Runs.pure frame.1.1))
    · exact Runs.pure rfl
  · intro result t6 regs6
    have phase6 := Decode.cycleExecReady_sameRegs regs6 phase5
    have rme : HaveRME () t6 = .ok false t6 := by
      rw [HaveRME, isFeatureImplemented_run, ((cycleExecReady_iff t6).1 phase6).2.1]
    refine Runs.bind (Runs.mono (P := fun b t => b = false ∧ t = t6) ?_ ?_)
    · refine ⟨false, t6, ?_, rfl, rfl⟩
      simp only [Bind.bind, EStateM.bind, rme, pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · rintro _ next ⟨rfl, eq⟩
      subst next
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, noFetch, Bool.and_false]
      have off := ((cycleExecReady_iff t6).1 phase6).1.off.speIdle
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t7 _ => ?_)
      simp only [off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Runs.bind (Runs.endT _ fun _ _ => Runs.pure trivial)


/-- For a non-secure host access, the first-stage execution is the only
memory-dependent operation in FullTranslate. The other operations run to completion. -/
theorem fullTranslate_noME_of_s1 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) (security : acc.ss = .SS_NonSecure)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (walk : ∀ f t, f.statuscode = .Fault_None → f.access = acc → f.secondstage = false →
      f.gpcf.gpf = .GPCF_None → t.regs = s.regs → t.mem = s.mem →
      Runs (AArch64_S1Translate f .Regime_EL20 va aligned acc) t (fun _ _ => True)) :
    NoME (AArch64_FullTranslate va acc aligned) s := by
  suffices total : Runs (AArch64_FullTranslate va acc aligned) s (fun _ _ => True) by
    obtain ⟨_, _, actual, _⟩ := total
    exact noME_of_ok actual
  have hreg : EvalTo (TranslationRegime acc.el) s .Regime_EL20 := by
    rw [el]
    exact EvalTo.ofDetH (regime0_det s) host rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans f1.1) fun f t3 f3 fields => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have entry := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono (walk f t4 fields.1 fields.2.1 fields.2.2.1 fields.2.2.2 entry.1 entry.2.1)
    (fun result t5 _ => ?_))
  obtain ⟨fault, ipa⟩ := result
  dsimp only
  split
  · exact Runs.regsQ (createFaulty_q va fault t5) rfl (fun _ _ _ _ => trivial)
  · refine Runs.bind (Runs.frameOk FrameOk.el2En fun _ _ _ => ?_)
    refine Runs.bind (Runs.assert (by rw [security]; rfl) ?_)
    simp only [show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact Runs.pure trivial


end IsaWitness.Chip.GB10.CacheMaintenance
end
