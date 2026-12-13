/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysWalkAux
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.UserView.ReleaseProjection.Part13
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleFormPremises
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysWalkAux
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F01
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F02
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F03
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F04
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F05
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysFrames.F06
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Descriptor
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.MaintenanceEvents
import IsaWitness.ModelIface.Step.UserView.ReleaseProjection.Part13
import IsaWitness.ModelIface.Step.UserView.ReleaseProjection
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Step.Shims

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSys`

Per-instruction paired step certificate (`FormStepSoundOn`) for `Sys.fullWitness` scoped to EL0,
the approved release walk controls + `PublicGicMmio`, and the 14 EL0 VA-based cache maintenance
selectors (`IC IVAU` + 13 `DC` VA-based cache ops), using the agreed `maintTrace` input to tie
the register operand across the two runs and `translateAddress_lowEq_sys` to pair
`AArch64_TranslateAddress`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.Leak
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

/-- The 14 EL0 VA-based cache maintenance `SYS` selectors (`IC IVAU` and the 13 VA-based `DC`
clean / clean-invalidate ops). -/
public def SysMaintSelector (x : Sys.Fields) : Prop :=
  let k := (x.op1, x.crn, x.crm, x.op2)
  k = (3#3, 7#4, 5#4, 1#3) ∨
  k = (3#3, 7#4, 10#4, 1#3) ∨ k = (3#3, 7#4, 10#4, 3#3) ∨ k = (3#3, 7#4, 10#4, 5#3) ∨
  k = (3#3, 7#4, 11#4, 1#3) ∨
  k = (3#3, 7#4, 12#4, 1#3) ∨ k = (3#3, 7#4, 12#4, 3#3) ∨ k = (3#3, 7#4, 12#4, 5#3) ∨
  k = (3#3, 7#4, 13#4, 1#3) ∨ k = (3#3, 7#4, 13#4, 3#3) ∨ k = (3#3, 7#4, 13#4, 5#3) ∨
  k = (3#3, 7#4, 14#4, 1#3) ∨ k = (3#3, 7#4, 14#4, 3#3) ∨ k = (3#3, 7#4, 14#4, 5#3)

/-- EL0 release-scoped entry condition for `Sys.fullWitness`. -/
public def SysEl0Entry (x : Sys.Fields) (s1 s2 : State) : Prop :=
  SysMaintSelector x ∧
  s1.regs.PSTATE.EL = EL0 ∧
  Register.__tlb_enabled.get s1.regs = false ∧
  featureAt s1.regs .FEAT_RME = false ∧
  featureAt s1.regs .FEAT_AA64EL3 = true ∧
  IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s1 = some .Regime_EL20 ∧
  _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1 ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1 ∧
  PublicGicMmio s1 s2

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

/-- Release controls bundled without the selector, preserved across pure register-preserving steps.
    -/
structure SysCtrl (s1 s2 : State) : Prop where
  el0 : s1.regs.PSTATE.EL = EL0
  tlb : Register.__tlb_enabled.get s1.regs = false
  rme : featureAt s1.regs .FEAT_RME = false
  el3 : featureAt s1.regs .FEAT_AA64EL3 = true
  reg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s1 = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1
  gic : PublicGicMmio s1 s2

theorem SysCtrl.of_same_regs_mem {s1 s2 t1 t2 : State} (h : SysCtrl s1 s2)
    (hr1 : t1.regs = s1.regs) (hm1 : t1.mem = s1.mem) (hm2 : t2.mem = s2.mem) :
    SysCtrl t1 t2 where
  el0 := by rw [hr1]; exact h.el0
  tlb := by rw [hr1]; exact h.tlb
  rme := by rw [hr1]; exact h.rme
  el3 := by rw [hr1]; exact h.el3
  reg := (TScope.ofRegs ⟨⟨h.tlb, h.rme⟩, h.reg, h.mde, h.hde⟩
    (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
    (by rw [hr1]) (by rw [hr1]) (by rw [hr1])).2.1
  mde := by rw [hr1]; exact h.mde
  hde := by rw [hr1]; exact h.hde
  gic := fun pa h1 h2 => by rw [hm1, hm2]; exact h.gic pa h1 h2

/-! ### `NoOk` lemmas for traps and aborts -/

def NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s ≠ .ok a t

theorem noOk_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (m >>= k) := by
  intro s b t h
  simp only [Bind.bind, EStateM.bind] at h
  cases hm : m s with
  | error e u => rw [hm] at h; cases h
  | ok a u => rw [hm] at h; exact hk a u b t h

theorem noOk_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : NoOk a) (hb : NoOk b) : NoOk (if c then a else b) := by
  split <;> assumption

theorem endOfInstruction_noOk : NoOk (EndOfInstruction ()) := by
  intro s a t h; unfold EndOfInstruction at h; cases h

theorem takeException_noOk (el : BitVec 2) (exc : ExceptionRecord) (pc : BitVec 64) (off : Int) :
    NoOk (AArch64_TakeException el exc pc off) :=
  IsaWitness.Std.UserView.Decode.takeException_noOk el exc pc off

local macro "nook_step" : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head EndOfInstruction; exact endOfInstruction_noOk)
    | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)
    | (ev_head Bind.bind; refine noOk_bind fun _ => ?_)
    | (ev_head ite; refine noOk_ite ?_ ?_))

theorem systemAccessTrap_noOk (el : BitVec 2) (ec : Nat) :
    NoOk (AArch64_SystemAccessTrap el ec) := by
  unfold AArch64_SystemAccessTrap
  nook_step

theorem undefinedFault_noOk : NoOk (AArch64_UndefinedFault ()) := by
  unfold AArch64_UndefinedFault
  nook_step

theorem abort_noOk (va : BitVec 64) (fault : FaultRecord) : NoOk (AArch64_Abort va fault) := by
  have hvc : ∀ f, NoOk (AArch64_VectorCatchException f) := fun f => by
    unfold AArch64_VectorCatchException; nook_step
  have hbp : ∀ f, NoOk (AArch64_BreakpointException f) := fun f => by
    unfold AArch64_BreakpointException; nook_step
  have hwp : ∀ v f, NoOk (AArch64_WatchpointException v f) := fun v f => by
    unfold AArch64_WatchpointException; nook_step
  have hia : ∀ v f, NoOk (AArch64_InstructionAbort v f) := fun v f => by
    unfold AArch64_InstructionAbort; nook_step
  have hda : ∀ v f, NoOk (AArch64_DataAbort v f) := fun v f => by
    unfold AArch64_DataAbort; nook_step
  have hgpc : ∀ v f, NoOk (TakeGPCException v f) := fun v f => by
    unfold TakeGPCException
    repeat' first
      | ev_beta
      | ev_jp
      | ev_hyp
      | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)
      | (ev_head Bind.bind; refine noOk_bind fun _ => ?_)
      | (ev_head ite; refine noOk_ite ?_ ?_)
  unfold AArch64_Abort
  refine noOk_bind fun _ => noOk_ite ?_ ?_
  · refine noOk_ite ?_ (hwp _ _)
    exact noOk_bind fun _ => noOk_ite (hvc _) (hbp _)
  · refine noOk_bind fun _ => noOk_ite (hgpc _ _) ?_
    exact noOk_ite (hia _ _) (hda _ _)

theorem bte_noOk (pc : BitVec 52) : NoOk (AArch64_BranchTargetException pc) := by
  unfold AArch64_BranchTargetException
  nook_step

/-! ### `SyncPair` combinators -/

@[irreducible] private def SyncPair {α : Type} (m : SailM α) : Prop :=
  ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State} {a1 a2 : α},
    LowEq D s1 s2 →
    m s1 = .ok a1 t1 →
    m s2 = .ok a2 t2 →
    a1 = a2 ∧ t1.events = s1.events ∧ t2.events = s2.events ∧
      t1.mem = s1.mem ∧ t2.mem = s2.mem ∧ t1.regs = s1.regs ∧ t2.regs = s2.regs ∧
      LowEq D t1 t2

theorem SyncPair.apply {α : Type} {m : SailM α} (h : SyncPair m)
    {D : Nat → Prop} {s1 s2 t1 t2 : State} {a1 a2 : α}
    (hlow : LowEq D s1 s2) (h1 : m s1 = .ok a1 t1) (h2 : m s2 = .ok a2 t2) :
    a1 = a2 ∧ t1.events = s1.events ∧ t2.events = s2.events ∧
      t1.mem = s1.mem ∧ t2.mem = s2.mem ∧ t1.regs = s1.regs ∧ t2.regs = s2.regs ∧
      LowEq D t1 t2 := by
  unfold SyncPair at h; exact h hlow h1 h2

theorem sync_pure {α : Type} (a : α) : SyncPair (pure a : SailM α) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩

theorem sync_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : SyncPair m) (hk : ∀ a, SyncPair (k a)) : SyncPair (m >>= k) := by
  unfold SyncPair at hm hk ⊢
  intro D s1 s2 t1 t2 b1 b2 hlow h1 h2
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hm1 : m s1 with
  | error e u => rw [hm1] at h1; cases h1
  | ok a1 u1 =>
    rw [hm1] at h1
    cases hm2 : m s2 with
    | error e u => rw [hm2] at h2; cases h2
    | ok a2 u2 =>
      rw [hm2] at h2
      obtain ⟨ha, he1, he2, hmm1, hmm2, hr1, hr2, hlow1⟩ := hm hlow hm1 hm2
      subst ha
      obtain ⟨hb, he1', he2', hmm1', hmm2', hr1', hr2', hlow2⟩ := hk a1 hlow1 h1 h2
      exact ⟨hb, he1'.trans he1, he2'.trans he2, hmm1'.trans hmm1, hmm2'.trans hmm2,
        hr1'.trans hr1, hr2'.trans hr2, hlow2⟩

theorem sync_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : SyncPair a) (hb : SyncPair b) : SyncPair (if c then a else b) := by
  split <;> assumption

theorem sync_readReg {α : Type} (r : RegisterRef Regs α)
    (hpub : ∀ {r1 r2 : Regs}, UserContentRegsEq r1 r2 → r.get r1 = r.get r2) :
    SyncPair (readReg r : SailM α) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  cases h1; cases h2
  exact ⟨hpub hlow.regs, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩

theorem lowEq_refl_local (D : Nat → Prop) (s : State) : LowEq D s s :=
  ⟨(userContentOf_self s.regs).symm, fun _ _ => rfl, rfl⟩

theorem sync_bind_pstate_el {α : Type} {k : BitVec 2 → SailM α}
    (hk : ∀ el, SyncPair (k el)) :
    SyncPair (readReg Register.PSTATE >>= fun p => k p.EL) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  have hel : s1.regs.PSTATE.EL = s2.regs.PSTATE.EL := by
    have hr := hlow.regs; unfold UserContentRegsEq at hr; rw [hr]; rfl
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
    Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
  rw [← hel] at h2
  exact (hk s1.regs.PSTATE.EL).apply hlow h1 h2

theorem sync_pstate_el :
    SyncPair (do let p ← readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  cases h1; cases h2
  have hr := hlow.regs; unfold UserContentRegsEq at hr
  exact ⟨by rw [hr]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩

theorem sync_occLabel (site : Nat) : SyncPair (occLabel site : SailM ChoiceLabel) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  unfold occLabel PreSail.occLabel at h1 h2
  cases h1; cases h2
  have hco : s1.choiceOcc = s2.choiceOcc := by
    simpa using congrArg (fun s : State => s.choiceOcc) hlow.rest
  refine ⟨by rw [hco], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨hlow.regs, hlow.mem, ?_⟩
  have hrest := hlow.rest
  cases s1; cases s2
  simp only at hco hrest ⊢
  cases hco
  simpa using hrest

theorem sync_chooseAt (p : Sail.Primitive) (l : ChoiceLabel) :
    SyncPair (PreSail.chooseAt p l : SailM p.reflect) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  unfold PreSail.chooseAt at h1 h2
  have hcs : s1.choiceState = s2.choiceState := by
    simpa using congrArg (fun s : State => s.choiceState) hlow.rest
  cases h1; cases h2
  refine ⟨by rw [hcs], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨hlow.regs, hlow.mem, ?_⟩
  have hrest := hlow.rest
  cases s1; cases s2
  simp only at hcs hrest ⊢
  cases hcs
  simpa using hrest

theorem sync_choose (p : Sail.Primitive) :
    SyncPair (PreSail.choose p : SailM p.reflect) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  unfold PreSail.choose at h1 h2
  have hcs : s1.choiceState = s2.choiceState := by
    simpa using congrArg (fun s : State => s.choiceState) hlow.rest
  cases h1; cases h2
  refine ⟨by rw [hcs], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨hlow.regs, hlow.mem, ?_⟩
  have hrest := hlow.rest
  cases s1; cases s2
  simp only at hcs hrest ⊢
  cases hcs
  simpa using hrest

theorem sync_feature (f : Feature) : SyncPair (IsFeatureImplemented f) := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  rw [Exception.isFeatureImplemented_run] at h1 h2
  cases h1; cases h2
  have hr := hlow.regs; unfold UserContentRegsEq at hr
  have hf : s1.regs.FeatureImpl = s2.regs.FeatureImpl := by rw [hr]; rfl
  exact ⟨featureAt_congr hf f, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩

theorem sync_haveEL (el : BitVec 2) : SyncPair (HaveEL el) := by
  unfold HaveEL
  exact sync_ite (sync_pure true)
    (sync_ite (sync_bind (sync_feature _) fun _ => sync_ite (sync_pure true) (sync_feature _))
              (sync_bind (sync_feature _) fun _ => sync_ite (sync_pure true) (sync_feature _)))

theorem syncPair_of_checked_proj {α : Type} {m : SailM α}
    (hc : Checked m)
    (hproj : ∀ s a t, m s = .ok a t →
      (t.regs, t.mem, t.events, t.cycleCount, t.sailOutput) =
      (s.regs, s.mem, s.events, s.cycleCount, s.sailOutput)) :
    SyncPair m := by
  unfold SyncPair
  intro D s1 s2 t1 t2 a1 a2 hlow h1 h2
  have hp1 := hproj s1 a1 t1 h1
  have hp2 := hproj s2 a2 t2 h2
  have hr1 : t1.regs = s1.regs := congrArg Prod.fst hp1
  have hr2 : t2.regs = s2.regs := congrArg Prod.fst hp2
  have hm1 : t1.mem = s1.mem := congrArg (fun x => x.2.1) hp1
  have hm2 : t2.mem = s2.mem := congrArg (fun x => x.2.1) hp2
  have he1 : t1.events = s1.events := congrArg (fun x => x.2.2.1) hp1
  have he2 : t2.events = s2.events := congrArg (fun x => x.2.2.1) hp2
  have hcyc1 : t1.cycleCount = s1.cycleCount := congrArg (fun x => x.2.2.2.1) hp1
  have hcyc2 : t2.cycleCount = s2.cycleCount := congrArg (fun x => x.2.2.2.1) hp2
  have hout1 : t1.sailOutput = s1.sailOutput := congrArg (fun x => x.2.2.2.2) hp1
  have hout2 : t2.sailOutput = s2.sailOutput := congrArg (fun x => x.2.2.2.2) hp2
  have hcs : s1.choiceState = s2.choiceState := by
    simpa using congrArg (fun s : State => s.choiceState) hlow.rest
  have hco : s1.choiceOcc = s2.choiceOcc := by
    simpa using congrArg (fun s : State => s.choiceOcc) hlow.rest
  have ha1 : AppendsEvents s1 t1 [] := by simp [AppendsEvents, he1]
  have ha2 : AppendsEvents s2 t2 [] := by simp [AppendsEvents, he2]
  have ⟨hav, _, hafter⟩ := hc.2 ⟨hlow.regs, hcs, hco⟩ h1 h2 ha1 ha2 (fun _ hp => nomatch hp)
  refine ⟨hav, he1, he2, hm1, hm2, hr1, hr2, ?_⟩
  refine ⟨hafter.pair.regs, fun pa hnotD => by rw [hm1, hm2]; exact hlow.mem pa hnotD, ?_⟩
  have hcs' := hafter.pair.oracle
  have hco' := hafter.pair.occurrences
  have hcyc : t1.cycleCount = t2.cycleCount := by
    rw [hcyc1, hcyc2]; simpa using congrArg (fun s : State => s.cycleCount) hlow.rest
  have hout : t1.sailOutput = t2.sailOutput := by
    rw [hout1, hout2]; simpa using congrArg (fun s : State => s.sailOutput) hlow.rest
  cases t1; cases t2
  simp only at hcs' hco' hcyc hout ⊢
  cases hcs'; cases hco'; cases hcyc; cases hout; rfl

def proj5 (s : State) := (s.regs, s.mem, s.events, s.cycleCount, s.sailOutput)

theorem isSecureBelowEL3_proj (s : State) :
    proj5 (Regime.isSecureBelowEL3 s).2 = proj5 s := by
  unfold Regime.isSecureBelowEL3; repeat' (split <;> try rfl)

theorem elK_proj (el : BitVec 2) (sec : Bool) (s : State) :
    proj5 (Regime.elK el sec s).2 = proj5 s := by
  unfold Regime.elK
  dsimp only
  repeat' (split <;> try dsimp only <;> try rfl)

theorem elUsing_proj (el : BitVec 2) (s : State) :
    proj5 (Regime.elUsing el s).2 = proj5 s := by
  unfold Regime.elUsing
  exact (elK_proj el (Regime.isSecureBelowEL3 s).1 _).trans (isSecureBelowEL3_proj s)

theorem sync_el2Enabled : SyncPair (EL2Enabled ()) :=
  syncPair_of_checked_proj (C6WalkQueryLeaf.ArmFull.Functions.EL2Enabled ()) fun s a t h => by
    rw [Regime.el2Enabled_run] at h
    cases h
    change proj5 (Regime.el2Enabled s).2 = proj5 s
    unfold Regime.el2Enabled Regime.isSecureEL2Enabled
    repeat' (split <;> try dsimp only <;> try rfl)
    all_goals first | rfl | exact elUsing_proj _ _

theorem sync_isInHost : SyncPair (IsInHost ()) :=
  syncPair_of_checked_proj (by unfold IsInHost; walk_query_step) (sysFrame_isInHost ())

theorem sync_asidRead : SyncPair (ASID_read ()) :=
  syncPair_of_checked_proj (by
    unfold ASID_read
    walk_query_step
    all_goals exact checkedRegRead _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))
    (sysFrame_asidRead ())

theorem sync_vmidRead : SyncPair (VMID_read ()) :=
  syncPair_of_checked_proj (by
    unfold VMID_read
    walk_query_step
    all_goals exact checkedRegRead _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))
    (sysFrame_vmidRead ())

theorem sync_impdef_podp : SyncPair (__IMPDEF_boolean "Memory system does not supports PoDP") := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  first | exact sync_pure _ |
      (refine sync_readReg _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))

theorem sync_impdef_pop : SyncPair (__IMPDEF_boolean "Memory system does not supports PoP") := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  first | exact sync_pure _ |
      (refine sync_readReg _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))

theorem sync_impdef_icTrans : SyncPair (__IMPDEF_boolean "Instruction Cache needs translation") :=
  by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  first | exact sync_pure _ |
      (refine sync_readReg _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))

theorem sync_dcNeedsTrans (opscope : CacheOpScope) :
    SyncPair (DCInstNeedsTranslation opscope) :=
  syncPair_of_checked_proj (by
    unfold DCInstNeedsTranslation
    simp only [ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.ImpDefBool,
      String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    walk_query_step
    all_goals exact checkedRegRead _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))
    (sysFrame_dcNeedsTrans opscope)

theorem sync_icNeedsTrans (opscope : CacheOpScope) :
    SyncPair (ICInstNeedsTranslation opscope) := by
  unfold ICInstNeedsTranslation; exact sync_impdef_icTrans

theorem sync_undef_bool_at (l : ChoiceLabel) : SyncPair (undefined_bool_at l ()) :=
  sync_chooseAt _ _

theorem sync_undef_bv_at (l : ChoiceLabel) (n : Nat) : SyncPair (undefined_bitvector_at l n) :=
  sync_chooseAt _ _

theorem sync_undef_int_at (l : ChoiceLabel) : SyncPair (undefined_int_at l ()) :=
  sync_chooseAt _ _

theorem sync_pick_at {α : Type} (l : ChoiceLabel) (xs : List α) :
    SyncPair (internal_pick_at l xs) := by
  cases xs with
  | nil => unfold SyncPair; intro D s1 s2 t1 t2 a1 a2 _ h1; cases h1
  | cons a rest =>
    have hbind : (internal_pick_at l (a :: rest) : SailM α) =
        (PreSail.chooseAt (.fin rest.length) l >>= fun idx => pure ((a :: rest).get idx)) := rfl
    rw [hbind]
    exact sync_bind (sync_chooseAt _ _) fun _ => sync_pure _

theorem sync_undef_secState (l : ChoiceLabel) : SyncPair (undefined_SecurityState l ()) := by
  unfold undefined_SecurityState; exact sync_pick_at _ _

theorem sync_undef_accessType (l : ChoiceLabel) : SyncPair (undefined_AccessType l ()) := by
  unfold undefined_AccessType; exact sync_pick_at _ _
theorem sync_undef_cacheOp (l : ChoiceLabel) : SyncPair (undefined_CacheOp l ()) := by
  unfold undefined_CacheOp; exact sync_pick_at _ _
theorem sync_undef_cacheOpScope (l : ChoiceLabel) : SyncPair (undefined_CacheOpScope l ()) := by
  unfold undefined_CacheOpScope; exact sync_pick_at _ _
theorem sync_undef_cacheType (l : ChoiceLabel) : SyncPair (undefined_CacheType l ()) := by
  unfold undefined_CacheType; exact sync_pick_at _ _
theorem sync_undef_paSpace (l : ChoiceLabel) : SyncPair (undefined_PASpace l ()) := by
  unfold undefined_PASpace; exact sync_pick_at _ _
theorem sync_undef_fullAddress (l : ChoiceLabel) : SyncPair (undefined_FullAddress l ()) := by
  unfold undefined_FullAddress
  exact sync_bind (sync_undef_paSpace _) fun _ => sync_bind (sync_undef_bv_at _ _) fun _ =>
      sync_pure _
theorem sync_undef_shareability (l : ChoiceLabel) : SyncPair (undefined_Shareability l ()) := by
  unfold undefined_Shareability; exact sync_pick_at _ _
theorem sync_undef_cachePASpace (l : ChoiceLabel) : SyncPair (undefined_CachePASpace l ()) := by
  unfold undefined_CachePASpace; exact sync_pick_at _ _
theorem sync_undef_memAtomicOp (l : ChoiceLabel) : SyncPair (undefined_MemAtomicOp l ()) := by
  unfold undefined_MemAtomicOp; exact sync_pick_at _ _
theorem sync_undef_vaRange (l : ChoiceLabel) : SyncPair (undefined_VARange l ()) := by
  unfold undefined_VARange; exact sync_pick_at _ _
theorem sync_undef_partidSpace (l : ChoiceLabel) : SyncPair (undefined_PARTIDspaceType l ()) := by
  unfold undefined_PARTIDspaceType; exact sync_pick_at _ _
theorem sync_undef_mpamInfo (l : ChoiceLabel) : SyncPair (undefined_MPAMinfo l ()) := by
  unfold undefined_MPAMinfo
  exact sync_bind (sync_undef_partidSpace _) fun _ =>
    sync_bind (sync_undef_bv_at _ _) fun _ =>
    sync_bind (sync_undef_bv_at _ _) fun _ => sync_pure _

local macro "sync_undef_step" : tactic =>
  `(tactic| repeat' first
    | (ev_head Bind.bind; refine sync_bind ?_ fun _ => ?_)
    | (ev_head Pure.pure; exact sync_pure _)
    | (ev_head undefined_bool_at; exact sync_undef_bool_at _)
    | (ev_head undefined_bitvector_at; exact sync_undef_bv_at _ _)
    | (ev_head undefined_int_at; exact sync_undef_int_at _)
    | (ev_head internal_pick_at; exact sync_pick_at _ _)
    | (ev_head undefined_AccessType; exact sync_undef_accessType _)
    | (ev_head undefined_SecurityState; exact sync_undef_secState _)
    | (ev_head undefined_CacheOp; exact sync_undef_cacheOp _)
    | (ev_head undefined_CacheOpScope; exact sync_undef_cacheOpScope _)
    | (ev_head undefined_CacheType; exact sync_undef_cacheType _)
    | (ev_head undefined_FullAddress; exact sync_undef_fullAddress _)
    | (ev_head undefined_PASpace; exact sync_undef_paSpace _)
    | (ev_head undefined_Shareability; exact sync_undef_shareability _)
    | (ev_head undefined_CachePASpace; exact sync_undef_cachePASpace _)
    | (ev_head undefined_MPAMinfo; exact sync_undef_mpamInfo _)
    | (ev_head undefined_PARTIDspaceType; exact sync_undef_partidSpace _))

theorem sync_undef_cacheRecord (l : ChoiceLabel) : SyncPair (undefined_CacheRecord l ()) := by
  unfold undefined_CacheRecord
  refine sync_bind (sync_undef_accessType _) fun _ => ?_
  refine sync_bind (sync_undef_cacheOp _) fun _ => ?_
  refine sync_bind (sync_undef_cacheOpScope _) fun _ => ?_
  refine sync_bind (sync_undef_cacheType _) fun _ => ?_
  refine sync_bind (sync_undef_bv_at _ _) fun _ => ?_
  refine sync_bind (sync_undef_fullAddress _) fun _ => ?_
  refine sync_bind (sync_undef_bv_at _ _) fun _ => ?_
  refine sync_bind (sync_undef_int_at _) fun _ => ?_
  refine sync_bind (sync_undef_int_at _) fun _ => ?_
  refine sync_bind (sync_undef_int_at _) fun _ => ?_
  refine sync_bind (sync_undef_shareability _) fun _ => ?_
  refine sync_bind (sync_undef_bool_at _) fun _ => ?_
  refine sync_bind (sync_undef_bool_at _) fun _ => ?_
  refine sync_bind (sync_undef_bv_at _ _) fun _ => ?_
  refine sync_bind (sync_undef_bool_at _) fun _ => ?_
  refine sync_bind (sync_undef_bv_at _ _) fun _ => ?_
  refine sync_bind (sync_undef_secState _) fun _ => ?_
  refine sync_bind (sync_undef_cachePASpace _) fun _ => ?_
  exact sync_pure _

theorem sync_unknown_shareability : SyncPair (__UNKNOWN_Shareability ()) := by
  unfold __UNKNOWN_Shareability
  exact sync_bind (sync_occLabel _) fun _ => by unfold undefined_Shareability; exact sync_pick_at _
      _

theorem sync_unknown_fullAddress : SyncPair (__UNKNOWN_FullAddress ()) := by
  unfold __UNKNOWN_FullAddress
  refine sync_bind (sync_occLabel _) fun _ => ?_
  unfold undefined_FullAddress undefined_PASpace
  exact sync_bind (sync_pick_at _ _) fun _ => sync_bind (sync_undef_bv_at _ _) fun _ => sync_pure _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
theorem checked_genMpam (kind : AccessType) (el : BitVec 2) :
    Checked (GenMPAMatEL kind el) := by
  unfold GenMPAMatEL
  refine checkedRunE (checkedBindE ?_ (fun _ => ?_))
  · exact checkedBindE (checkedLiftE (pairedOccLabel 768))
      (fun label => checkedLiftE (checkedUnknownVector label 2))
  · refine checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_query_step
    · change CheckedE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine checkedPstateBindE (fun _ => rfl) fun p => ?_
      exact checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact checkedExceptCont _ _ (fun _ => checkedPureE _)
    · exact checkedPureE _
    · refine checkedExceptCont _ _ ?_
      intro pair
      walk_query_step

theorem sync_newAccDesc_dc : SyncPair (NewAccDesc .AccessType_DC) := by
  refine syncPair_of_checked_proj ?_ (sysFrame_newAccDesc .AccessType_DC)
  exact checkedNewDescriptorFromQueries .AccessType_DC
      C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL
    (checkedCurrentMPAM .AccessType_DC (checked_genMpam .AccessType_DC))

theorem sync_newAccDesc_ic : SyncPair (NewAccDesc .AccessType_IC) := by
  refine syncPair_of_checked_proj ?_ (sysFrame_newAccDesc .AccessType_IC)
  exact checkedNewDescriptorFromQueries .AccessType_IC
      C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL
    (checkedCurrentMPAM .AccessType_IC (checked_genMpam .AccessType_IC))

theorem sync_createAccDescDC (cache : CacheRecord) : SyncPair (CreateAccDescDC cache) := by
  unfold CreateAccDescDC
  exact sync_bind sync_newAccDesc_dc fun _ => sync_pure _

theorem sync_createAccDescIC (cache : CacheRecord) : SyncPair (CreateAccDescIC cache) := by
  unfold CreateAccDescIC
  exact sync_bind sync_newAccDesc_ic fun _ => sync_pure _

theorem haveSecureState_true {s : State}
    (hel3 : featureAt s.regs .FEAT_AA64EL3 = true)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    HaveSecureState () s = .ok true s := by
  have hhel3 : Regime.haveEL s.regs EL3 = true := by
    unfold Regime.haveEL
    simp only [EL3, EL2, EL1, EL0, BitVec.reduceBEq, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hel3, Bool.true_or]
  unfold HaveSecureState HaveRME
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
    Regime.haveEL_run, hhel3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Exception.isFeatureImplemented_run, hrme]

@[irreducible]
def PresRegs {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.regs = s.regs

theorem PresRegs.apply {α : Type} {m : SailM α} (h : PresRegs m)
    {s t : State} {a : α} (hm : m s = .ok a t) : t.regs = s.regs := by
  unfold PresRegs at h; exact h s a t hm

theorem pr_pure {α : Type} (a : α) : PresRegs (pure a : SailM α) := by
  unfold PresRegs; intro s a0 t h; cases h; rfl

theorem pr_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : PresRegs m) (hk : ∀ a, PresRegs (k a)) : PresRegs (m >>= k) := by
  unfold PresRegs at hm ⊢
  intro s b t h
  simp only [Bind.bind, EStateM.bind] at h
  cases h1 : m s with
  | error e u => rw [h1] at h; cases h
  | ok a u => rw [h1] at h; exact ((hk a).apply h).trans (hm s a u h1)

theorem pr_chooseAt (k : Primitive) (l : ChoiceLabel) : PresRegs (PreSail.chooseAt k l) := by
  unfold PresRegs; intro s a t h; unfold PreSail.chooseAt at h; cases h; rfl

theorem pr_pick (l : ChoiceLabel) {α : Type} (xs : List α) : PresRegs (internal_pick_at l xs) := by
  cases xs with
  | nil => unfold PresRegs; intro s a t h; cases h
  | cons a rest => exact pr_bind (pr_chooseAt _ _) fun _ => pr_pure _

theorem pr_undef_ad (l : ChoiceLabel) : PresRegs (undefined_AccessDescriptor l ()) := by
  unfold undefined_AccessDescriptor undefined_AccessType undefined_SecurityState
    undefined_MemAtomicOp undefined_CacheOp undefined_CacheOpScope undefined_CacheType
    undefined_VARange undefined_MPAMinfo undefined_PARTIDspaceType
    undefined_bool_at undefined_bitvector_at
    PreSail.undefined_bool_at PreSail.undefined_bitvector_at
  repeat' first
    | (ev_head Pure.pure; exact pr_pure _)
    | (ev_head PreSail.chooseAt; exact pr_chooseAt _ _)
    | (ev_head internal_pick_at; exact pr_pick _ _)
    | (ev_head Bind.bind; refine pr_bind ?_ fun _ => ?_)

theorem newAccDesc_el {acctype : AccessType} {s t : State} {ad : AccessDescriptor}
    (hel : s.regs.PSTATE.EL = EL0)
    (h : NewAccDesc acctype s = .ok ad t) :
    ad.el = EL0 := by
  have hregs_undef : ∀ (l : ChoiceLabel) (s0 u0 : State) (a0 : AccessDescriptor),
      undefined_AccessDescriptor l () s0 = .ok a0 u0 → u0.regs = s0.regs :=
    fun l _ _ _ hu => (pr_undef_ad l).apply hu
  unfold NewAccDesc at h
  simp only [Bind.bind, EStateM.bind] at h
  cases ho : (occLabel 769 : SailM ChoiceLabel) s with
  | error e u => rw [ho] at h; cases h
  | ok l u0 =>
    rw [ho] at h; dsimp only at h
    have hr0 : u0.regs = s.regs := by unfold occLabel PreSail.occLabel at ho; cases ho; rfl
    cases ha : undefined_AccessDescriptor l () u0 with
    | error e u => rw [ha] at h; cases h
    | ok a0 u1 =>
      rw [ha] at h; dsimp only at h
      have hr1 : u1.regs = s.regs := (hregs_undef l u0 u1 a0 ha).trans hr0
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
        Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, hr1, hel] at h
      cases hs : SecurityStateAtEL EL0 u1 with
      | error e u => rw [hs] at h; cases h
      | ok ss u2 =>
        rw [hs] at h; dsimp only at h
        cases hm : GenMPAMcurEL acctype u2 with
        | error e u => rw [hm] at h; cases h
        | ok mp u3 =>
          rw [hm] at h; dsimp only at h
          cases h
          rfl

theorem createAccDescDC_el {cache : CacheRecord} {s t : State} {ad : AccessDescriptor}
    (hel : s.regs.PSTATE.EL = EL0) (h : CreateAccDescDC cache s = .ok ad t) : ad.el = EL0 := by
  unfold CreateAccDescDC at h
  simp only [Bind.bind, EStateM.bind] at h
  cases h1 : NewAccDesc .AccessType_DC s with
  | error e u => rw [h1] at h; cases h
  | ok a0 u1 => rw [h1] at h; simp only [Pure.pure, EStateM.pure] at h; cases h; dsimp only; exact
      newAccDesc_el hel h1

theorem createAccDescIC_el {cache : CacheRecord} {s t : State} {ad : AccessDescriptor}
    (hel : s.regs.PSTATE.EL = EL0) (h : CreateAccDescIC cache s = .ok ad t) : ad.el = EL0 := by
  unfold CreateAccDescIC at h
  simp only [Bind.bind, EStateM.bind] at h
  cases h1 : NewAccDesc .AccessType_IC s with
  | error e u => rw [h1] at h; cases h
  | ok a0 u1 => rw [h1] at h; simp only [Pure.pure, EStateM.pure] at h; cases h; dsimp only; exact
      newAccDesc_el hel h1

theorem cacheOp_run (c : CacheRecord) (s : State) :
    CACHE_OP c s = .ok () { s with events := s.events.push (.cacheOp c) } := rfl

theorem cacheOp_lowEq {D : Nat → Prop} {s1 s2 t1 t2 : State} {c : CacheRecord}
    (hlow : LowEq D s1 s2)
    (h1 : CACHE_OP c s1 = .ok () t1) (h2 : CACHE_OP c s2 = .ok () t2) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  rw [cacheOp_run] at h1 h2
  cases h1; cases h2
  have ha1 : ({ s1 with events := s1.events.push (.cacheOp c) }).events.toList =
      s1.events.toList ++ [.cacheOp c] := by simp [Array.toList_push]
  have ha2 : ({ s2 with events := s2.events.push (.cacheOp c) }).events.toList =
      s2.events.toList ++ [.cacheOp c] := by simp [Array.toList_push]
  rw [eventDelta_of_append ha1, eventDelta_of_append ha2]
  refine ⟨rfl, ?_⟩
  exact ⟨hlow.regs, fun pa hnot => hlow.mem pa (fun hd => hnot (.inl hd)),
    by have hr := hlow.rest; cases s1; cases s2; cases hr; rfl⟩


theorem bind_congr_sys {α β : Type} {m : SailM α} {f g : α → SailM β} {u : State}
    (h : ∀ a v, f a v = g a v) : (m >>= f) u = (m >>= g) u := by
  cases hm : m u <;> simp only [Bind.bind, EStateM.bind, hm, h]


end
end IsaWitness.Std.Leak
