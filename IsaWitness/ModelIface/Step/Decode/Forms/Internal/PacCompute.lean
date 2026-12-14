/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
    IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

private def Returns {α : Type} (a : SailM α) (s : State) : Prop :=
  ∃ v t, a s = .ok v t

private theorem returns_pure {α : Type} (v : α) (s : State) : Returns (pure v) s :=
  ⟨v, s, rfl⟩

private theorem returns_bind {α β : Type} {a : SailM α} {f : α → SailM β} {s : State}
    (head : Returns a s) (tail : ∀ v t, Returns (f v) t) : Returns (a >>= f) s := by
  obtain ⟨v, t, first⟩ := head
  obtain ⟨r, u, rest⟩ := tail v t
  exact ⟨r, u, by simp only [Bind.bind, EStateM.bind, first]; exact rest⟩

private theorem returns_draw (site width : Nat) (s : State) :
    Returns (do let label ← PreSail.occLabel site; undefined_bitvector_at label width) s := by
  obtain ⟨v, t, ran, _⟩ := keeps_occ_draw site _ (fun _ _ => ⟨_, rfl⟩) s
  exact ⟨v, t, ran⟩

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
theorem computePACQARMA3_returns (data modifier key0 key1 : BitVec 64) (s : State) :
    ∃ value after, ComputePACQARMA data modifier key0 key1 true s = .ok value after := by
  change Returns (ComputePACQARMA data modifier key0 key1 true) s
  unfold ComputePACQARMA
  simp only [↓reduceIte, pure_bind]
  refine returns_bind (returns_draw 1290 64 s) fun _ t => ?_
  repeat (first
    | refine returns_bind (returns_read Register.RC _) fun _ _ => ?_
    | refine returns_bind (returns_write Register.RC _ _) fun _ _ => ?_)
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
    refine returns_bind (qarma3Sub_returns _ _) fun _ _ => ?_
    refine returns_bind (tweak_returns _ _) fun _ _ => ?_
    exact returns_pure _ _
  · obtain ⟨roundkey, runningmod, workingval⟩ := first
    refine returns_bind (shuffle_returns _ firstState) fun shuffled u1 => ?_
    refine returns_bind (mult_returns shuffled u1) fun mixed u2 => ?_
    refine returns_bind (qarma3Sub_returns mixed u2) fun substituted u3 => ?_
    refine returns_bind (shuffle_returns substituted u3) fun shuffled u4 => ?_
    refine returns_bind (mult_returns shuffled u4) fun mixed u5 => ?_
    refine returns_bind (invShuffle_returns (key1 ^^^ mixed) u5) fun shuffled u6 => ?_
    refine returns_bind (qarma3Sub_returns shuffled u6) fun substituted u7 => ?_
    refine returns_bind (mult_returns substituted u7) fun mixed u8 => ?_
    refine returns_bind (invShuffle_returns mixed u8) fun shuffled u9 => ?_
    refine returns_bind ?_ fun out u => returns_pure _ u
    refine returns_bind ?_ fun out u => returns_pure out u
    apply returns_forIn
    intro i acc current
    obtain ⟨roundkey, runningmod, workingval⟩ := acc
    refine returns_bind (qarma3Sub_returns _ _) fun val next => ?_
    refine returns_bind ?_ fun narrowed middle => ?_
    · split
      · exact returns_bind (mult_returns _ _) fun _ _ => invShuffle_returns _ _
      · exact returns_pure _ _
    refine returns_bind (tweakInv_returns _ _) fun _ _ => ?_
    refine returns_bind (returns_read Register.RC _) fun _ _ => ?_
    exact returns_pure _ _

private def withoutRoundConstants (s : State) :=
  (Register.RC.set (Vector.replicate 5 0#64) s.regs, s.mem, s.tags, s.events)

set_option maxHeartbeats 3000000 in
source_success_projection_frame qarma3_controls :
  (fun (data modifier key0 key1 : BitVec 64) => ComputePACQARMA data modifier key0 key1 true)
  using withoutRoundConstants

theorem computePACQARMA3_frame (data modifier key0 key1 value : BitVec 64) (s t : State)
    (ran : ComputePACQARMA data modifier key0 key1 true s = .ok value t) :
    (Register.RC.set (Register.RC.get s.regs) t.regs = s.regs) ∧
      t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  have frame := qarma3_controls data modifier key0 key1 s value t ran
  have regs := congrArg (·.1) frame
  have others : t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events :=
    ⟨congrArg (·.2.1) frame, congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩
  refine ⟨?_, others⟩
  change Register.RC.set (Vector.replicate 5 0#64) t.regs =
    Register.RC.set (Vector.replicate 5 0#64) s.regs at regs
  calc
    Register.RC.set (Register.RC.get s.regs) t.regs =
        Register.RC.set (Register.RC.get s.regs) (Register.RC.set (Vector.replicate 5 0#64) t.regs)
            :=
          rfl
    _ = Register.RC.set (Register.RC.get s.regs) (Register.RC.set (Vector.replicate 5 0#64) s.regs)
        :=
      congrArg (Register.RC.set (Register.RC.get s.regs)) regs
    _ = s.regs := by cases s.regs; rfl

/-- The measured authentication features select QARMA3 in the model's
non-generic pointer-authentication computation. -/
theorem computePAC_auth_qarma3 (data modifier key0 key1 : BitVec 64) (s : State)
    (noImp : featureAt s.regs .FEAT_PACIMP = false)
        (qarma3 : featureAt s.regs .FEAT_PACQARMA3 = true) :
    ComputePAC data modifier key0 key1 false s = ComputePACQARMA data modifier key0 key1 true s :=
      by
  simp only [ComputePAC, UsePACIMP, HavePACIMPAuth, UsePACQARMA3, HavePACQARMA3Auth,
    feature_run, noImp, qarma3, Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte]

end IsaWitness.Std.UserView.Decode
end
