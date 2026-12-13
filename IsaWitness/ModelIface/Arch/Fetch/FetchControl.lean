/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

-- CORE: the exact A64 EL0 software-step check with the debug control disabled.
open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

private theorem readFrame {α : Type} (r : RegisterRef Regs α) :
    FrameOk (ArmFull.readReg r) :=
  fun s => ⟨r.get s.regs, s, rfl, Frame.refl s⟩

private theorem haveELFrame (el : BitVec 2) : FrameOk (HaveEL el) :=
  fun s => ⟨haveEL s.regs el, s, haveEL_run el s, Frame.refl s⟩

private theorem frameBumps (sites : List Nat) (s : State) : Frame s
    (IsaWitness.Std.BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => exact Frame.refl s
  | cons l ls ih =>
      exact (show Frame s (bumpState l s) from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans (ih _)

private theorem frameSkip (sites : List Nat) (s : State) : Frame s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact Frame.refl s
  | cons l ls ih =>
      exact (show Frame s (bumpState l s) from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans (ih _)

private theorem currentSec (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs) :
    Runs (CurrentSecurityState ()) s (fun v t => v = security0 s.regs ∧ Frame s t) := by
  unfold CurrentSecurityState
  refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
  exact ⟨_, _, securityStateAtEL_run' _ hel s ha hv, rfl, frameSkip _ _⟩

private theorem usingAbove (s : State) (el : BitVec 2) (ha : noAArch32Above s.regs) (above : el ≠
    EL0) :
    Runs (ELUsingAArch32 el) s (fun b t => b = false ∧ Frame s t) := by
  have run := elUsing_run el s above
  rw [elUsingSites el s ha above] at run
  exact ⟨_, _, run, rfl, frameBumps _ _⟩

private theorem frameIte {α : Type} {p : Prop} [Decidable p] {x y : SailM α}
    (hx : p → FrameOk x) (hy : ¬p → FrameOk y) : FrameOk (if p then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

private theorem doubleLockFrame (s : State) (ha : noAArch32Above s.regs) :
    Runs (DoubleLockStatus ()) s (fun _ t => Frame s t) := by
  unfold DoubleLockStatus
  refine Runs.bind (Runs.frameOk (by unfold HaveDoubleLock; frame2_tac) fun _ v f => ?_)
  refine Runs.ite (fun _ => Runs.pure f) (fun _ => ?_)
  refine Runs.bind (Runs.mono (usingAbove v EL1 (f.1 ▸ ha) (by decide)) fun _ w h => ?_)
  obtain ⟨rfl, g⟩ := h
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.frameOk (by
    repeat (first
      | exact readFrame _
      | exact (fun s => ⟨_, s, IsaWitness.Std.halted_run s, Frame.refl s⟩)
      | exact FrameOk.ofQuiet (Quiet.pure _)
      | refine FrameOk.bind ?_ (fun _ => ?_)
      | refine frameIte (fun _ => ?_) (fun _ => ?_))) fun _ _ body => f.trans (g.trans body)

private theorem frameRegBind {α β : Type} {m : SailM α} {next : α → SailM β} {s : State}
    (p : RegsFrameOk m s) (q : ∀ a, RegsFrameOk (next a) s) : RegsFrameOk (m >>= next) s := by
  intro t ht
  refine Runs.bind (Runs.regsFrameOk p ht fun a u f => ?_)
  exact Runs.regsFrameOk (q a) (f.1.trans ht) fun _ _ g => f.trans g

private theorem frameRegIte {α : Type} {p : Prop} [Decidable p] {x y : SailM α} {s : State}
    (hx : p → RegsFrameOk x s) (hy : ¬p → RegsFrameOk y s) : RegsFrameOk (if p then x else y) s :=
        by
  split
  · exact hx ‹_›
  · exact hy ‹_›

macro "debug_query_frames" extra:term : tactic => `(tactic| repeat (first
  | exact $extra
  | exact fun t _ => readFrame _ t
  | exact fun t _ => haveELFrame _ t
  | exact fun t _ => ⟨featureAt t.regs _, t, IsaWitness.Std.feature_run _ t, Frame.refl t⟩
  | exact fun t _ => FrameOk.occ _ t
  | exact fun t _ => FrameOk.undefBool _ t
  | exact fun t _ => FrameOk.undefBvAt _ _ t
  | exact fun t _ => ⟨_, t, IsaWitness.Std.halted_run t, Frame.refl t⟩
  | exact fun t _ => ⟨_, t, rfl, Frame.refl t⟩
  | refine frameRegBind ?_ (fun _ => ?_)
  | refine frameRegIte (fun _ => ?_) (fun _ => ?_)))

private theorem generateFromNS (s : State) (ha : noAArch32Above s.regs) (mask : BitVec 1) :
    RegsFrameOk (AArch64_GenerateDebugExceptionsFrom EL0 .SS_NonSecure mask) s := by
  have lock : RegsFrameOk (DoubleLockStatus ()) s :=
    fun t ht => doubleLockFrame t (ht.symm ▸ ha)
  unfold AArch64_GenerateDebugExceptionsFrom
  simp (config := { decide := true }) only
    [show (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false from rfl,
      ite_true, Bool.and_false, ite_false, pure_bind]
  intro t ht
  refine Runs.bind (Runs.regsFrameOk (by debug_query_frames lock) ht fun _ a f0 => ?_)
  refine Runs.ite (fun _ => Runs.pure f0) (fun _ => ?_)
  refine Runs.bind (Runs.regsFrameOk (by debug_query_frames lock) (f0.1.trans ht) fun _ b f1 => ?_)
  have f2 := f0.trans f1
  refine Runs.bind (Runs.regsFrameOk (by debug_query_frames lock) (f2.1.trans ht) fun _ c f3 => ?_)
  have f4 := f2.trans f3
  refine Runs.bind (Runs.bind (Runs.frameOk (haveELFrame EL3) fun _ d f5 => ?_))
  have f6 := f4.trans f5
  refine Runs.pure ?_
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  exact Runs.regsFrameOk (by debug_query_frames lock) (f6.1.trans ht) fun _ _ h => f6.trans h

private theorem haveA64Frame : FrameOk (HaveAArch64 ()) := by
  intro t
  have h : RegsFrameOk (HaveAArch64 ()) t := by unfold HaveAArch64; debug_query_frames readFrame
  exact h t rfl

private theorem targetFromNS (s : State) (ha : noAArch32Above s.regs) :
    Runs (DebugTargetFrom .SS_NonSecure) s
      (fun el t => (el = EL1 ∨ el = EL2) ∧ Frame s t) := by
  unfold DebugTargetFrom
  simp only [show (SecurityState.SS_NonSecure != SecurityState.SS_Secure) = true from rfl,
    show (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false from rfl,
    ite_true, Bool.and_false]
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 650) fun l _ f => ?_))
  refine Runs.frameOk (FrameOk.undefBool l) fun _ v g => ?_
  have f0 := f.trans g
  refine Runs.bind (Runs.regsFrameOk (by
    refine frameRegBind (fun t _ => haveELFrame EL2 t) fun b => ?_
    exact frameRegIte (fun _ t _ => ⟨_, t, rfl, Frame.refl t⟩) (fun _ t _ =>
        ⟨_, t, rfl, Frame.refl t⟩))
    f0.1 fun ev t fev => ?_)
  have f1 := f0.trans fev
  have route : RegsFrameOk (if ev then do
      let old ← ELUsingAArch32 EL2
      if old then
        (do
          if (← do let d ← HDCR_read (); pure (_get_HDCR_Type_TDE d == 1#1)) then pure true
          else do let h ← HCR_read (); pure (_get_HCR_Type_TGE h == 1#1))
      else
        (do
          if (← do let d ← ArmFull.readReg Register.MDCR_EL2; pure (_get_MDCR_EL2_Type_TDE d ==
                     1#1)) then pure true
          else do let h ← ArmFull.readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TGE h == 1#1))
      else (pure false : SailM Bool)) s := by
    refine frameRegIte ?_ (fun _ => fun z _ => ⟨_, z, rfl, Frame.refl z⟩)
    intro _ z hz
    refine Runs.bind (Runs.mono (usingAbove z EL2 (hz.symm ▸ ha) el2_ne) fun _ zz hh => ?_)
    obtain ⟨rfl, ff⟩ := hh
    simp only [Bool.false_eq_true, ite_false]
    exact Runs.regsFrameOk (by debug_query_frames (FrameOk.undefBool)) (ff.1.trans hz) fun _ _ f =>
        ff.trans f
  refine Runs.bind (Runs.regsFrameOk route f1.1 fun flag z hz => ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 651) fun l _ hl => ?_))
  refine Runs.frameOk (FrameOk.undefBvAt l 2) fun _ y hy => ?_
  have frame := f1.trans (hz.trans (hl.trans hy))
  refine Runs.ite (fun _ => Runs.pure ⟨Or.inr rfl, frame⟩) (fun _ => ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (haveELFrame EL3) fun _ _ he => ?_))
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind (Runs.frameOk haveA64Frame fun _ _ hf =>
      Runs.pure (Runs.pure (Runs.pure ⟨Or.inl rfl, frame.trans (he.trans hf)⟩)))))
    (fun _ => Runs.bind (Runs.pure (Runs.pure (Runs.pure ⟨Or.inl rfl, frame.trans he⟩))))

private theorem targetNS (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs)
    (ns : security0 s.regs = .SS_NonSecure) :
    Runs (DebugTarget ()) s (fun el t => (el = EL1 ∨ el = EL2) ∧ Frame s t) := by
  unfold DebugTarget
  refine Runs.bind (Runs.mono (currentSec s hel ha hv) fun _ t ht => ?_)
  obtain ⟨rfl, f⟩ := ht
  rw [ns]
  exact Runs.mono (targetFromNS t (f.1.symm ▸ ha)) fun _ _ h => ⟨h.1, f.trans h.2⟩

theorem generateNS (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs)
    (ns : security0 s.regs = .SS_NonSecure) :
    Runs (AArch64_GenerateDebugExceptions ()) s (fun _ t => Frame s t) := by
  unfold AArch64_GenerateDebugExceptions
  refine Runs.bind (Runs.mono (currentSec s hel ha hv) fun _ t ht => ?_)
  obtain ⟨rfl, f⟩ := ht
  refine Runs.bind ⟨t.regs.PSTATE, t, rfl, ?_⟩
  refine Runs.bind ⟨t.regs.PSTATE, t, rfl, ?_⟩
  have te : t.regs.PSTATE.EL = EL0 := by rw [f.1, hel]
  rw [ns, te]
  exact Runs.regsFrameOk (generateFromNS s ha _) f.1 fun _ _ g => f.trans g

private theorem setStepFrame {s t : State} (f : Frame s t) :
    Frame { s with regs := Register.__InstructionStep.set false s.regs }
          { t with regs := Register.__InstructionStep.set false t.regs } :=
  ⟨congrArg (Register.__InstructionStep.set false) f.1, f.2⟩

/-- At A64 EL0 with software step disabled, the model resets the per-instruction step latch. -/
theorem checkSoftwareStep_off (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs)
    (ns : security0 s.regs = .SS_NonSecure)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Runs (CheckSoftwareStep ()) s (fun _ t =>
      Frame { s with regs := Register.__InstructionStep.set false s.regs } t) := by
  unfold CheckSoftwareStep
  refine Runs.bind (Runs.bind (Runs.mono (targetNS s hel ha hv ns) fun el v h => ?_))
  obtain ⟨target, f⟩ := h
  have nonzero : el ≠ EL0 := by rcases target with rfl | rfl <;> decide
  refine Runs.bind (Runs.mono (usingAbove v el (f.1.symm ▸ ha) nonzero) fun _ t ht => ?_)
  obtain ⟨rfl, g⟩ := ht
  simp only [Bool.not_false, ite_true, pure_bind]
  have frame := f.trans g
  have hel' : t.regs.PSTATE.EL = EL0 := by rw [frame.1, hel]
  refine Runs.bind (Runs.mono (generateNS t hel' (frame.1.symm ▸ ha) (frame.1.symm ▸ hv)
    (by rw [frame.1, ns])) fun _ u hf => ?_)
  have fromStart := frame.trans hf
  refine Runs.ite (fun _ => ?_) (fun _ => ?_)
  · refine Runs.bind ⟨Register.MDSCR_EL1.get u.regs, u, rfl, ?_⟩
    have disabled : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1 := by
      rw [fromStart.1, off]
    dsimp only
    rw [disabled]
    refine Runs.pure ?_
    simp only [BitVec.reduceBEq, Bool.false_eq_true, Bool.not_false, ite_false, ite_true, pure_bind]
    exact Runs.bind ⟨(), _, rfl, Runs.pure (setStepFrame fromStart)⟩
  · refine Runs.pure ?_
    simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true, pure_bind]
    exact Runs.bind ⟨(), _, rfl, Runs.pure (setStepFrame fromStart)⟩

omit hMF in
private def fetchFrame (s : State) :=
  (s.regs, s.mem, s.events, s.choiceState, s.cycleCount, s.sailOutput, s.tags)

set_option maxRecDepth 8192 in
source_success_projection_frame createIFetch_frame :
  (fun (_ : Unit) => CreateAccDescIFetch ()) using fetchFrame

/-- A selected IFETCH descriptor has fetch permissions and no tag or transaction request. -/
theorem ifetchAcc_run {s : State} {acc : AccessDescriptor} (h : ifetchAcc s = some acc) :
    Runs (CreateAccDescIFetch ()) s (fun a t =>
      a = acc ∧ Frame s t ∧ accessOf a true = fetchAccess ∧
        a.tagchecked = false ∧ a.transactional = false) := by
  have fields : OkAll (CreateAccDescIFetch ()) (fun a =>
      accessOf a true = fetchAccess ∧ a.tagchecked = false ∧ a.transactional = false) := by
    unfold CreateAccDescIFetch NewAccDesc
    repeat (refine OkAll.bind (fun _ => ?_))
    exact OkAll.pure ⟨rfl, rfl, rfl⟩
  unfold ifetchAcc runVal at h
  cases run : CreateAccDescIFetch () s with
  | error e t => simp [run] at h
  | ok a t =>
    simp only [run, Option.some.injEq] at h
    have projected := createIFetch_frame () s a t run
    have framed : Frame s t :=
      ⟨congrArg Prod.fst projected, congrArg (fun q => q.2.1) projected,
        congrArg (fun q => q.2.2.1) projected, congrArg (fun q => q.2.2.2.1) projected,
        congrArg (fun q => q.2.2.2.2.1) projected, congrArg (fun q => q.2.2.2.2.2.1) projected,
        congrArg (fun q => q.2.2.2.2.2.2) projected⟩
    exact ⟨a, t, run, h, framed, fields s a t run⟩

end IsaWitness.Std.UserView
