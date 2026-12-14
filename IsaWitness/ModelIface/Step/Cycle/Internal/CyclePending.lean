/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! A successful false result from the pending-interrupt check leaves the cycle's
observations unchanged. The transactional and interrupt-entry paths can only return true. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive (Same Keeps)
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[irreducible] def RmteKeep {α : Type} (p : SailM α) : Prop := Preserves rmte p

private theorem rmteKeep_iff {α : Type} (p : SailM α) : RmteKeep p ↔ Preserves rmte p := by
  unfold RmteKeep; exact Iff.rfl

private theorem rk_pure {α : Type} (a : α) : RmteKeep (pure a) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    RmteKeep (EStateM.throw e : SailM α) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_readReg {α : Type} (r : RegisterRef Regs α) :
    RmteKeep (readReg r) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_occLabel (n : Nat) : RmteKeep (occLabel n) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    RmteKeep (PreSail.chooseAt q l) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_undefBV (l : ChoiceLabel) (n : Nat) :
    RmteKeep (PreSail.undefined_bitvector_at l n) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_undefBool (l : ChoiceLabel) (u : Unit) :
    RmteKeep (PreSail.undefined_bool_at l u) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_undefInt (l : ChoiceLabel) (u : Unit) :
    RmteKeep (PreSail.undefined_int_at l u) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_undefNat (l : ChoiceLabel) (u : Unit) :
    RmteKeep (PreSail.undefined_nat_at l u) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_choose (q : Sail.Primitive) :
    RmteKeep (PreSail.choose q) := (rmteKeep_iff _).2 (fun _ => rfl)
private theorem rk_bind {α β : Type} (p : SailM α) (f : α → SailM β)
    (hp : RmteKeep p) (hf : ∀ a, RmteKeep (f a)) : RmteKeep (p >>= f) :=
  (rmteKeep_iff _).2 fun s => by
    have h1 := (rmteKeep_iff p).1 hp s
    simp only [Bind.bind, EStateM.bind]
    cases hp_s : p s with
    | error e t => rw [hp_s] at h1; exact h1
    | ok a t => rw [hp_s] at h1; exact ((rmteKeep_iff (f a)).1 (hf a) t).trans h1
private theorem rk_ite {α : Type} {c : Prop} [Decidable c] {t e : SailM α}
    (ht : c → RmteKeep t) (he : ¬c → RmteKeep e) : RmteKeep (if c then t else e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›
private theorem rk_dite {α : Type} {c : Prop} [Decidable c] {t : c → SailM α} {e : ¬c → SailM α}
    (ht : ∀ h, RmteKeep (t h)) (he : ∀ h, RmteKeep (e h)) : RmteKeep (dite c t e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›
private theorem rk_map {α β : Type} (f : α → β) (p : SailM α) (hp : RmteKeep p) :
    RmteKeep (f <$> p) :=
  (rmteKeep_iff _).2 fun s => by
    have h1 := (rmteKeep_iff p).1 hp s
    simp only [Functor.map, EStateM.map]
    cases hp_s : p s <;> rw [hp_s] at h1 <;> exact h1
private theorem rk_assert (c : Bool) (m : String) : RmteKeep (ArmFull.assert c m) :=
  (rmteKeep_iff _).2 fun s => by cases c <;> rfl
private theorem rk_cast {α β : Type} (h : α = β) (p : SailM α) (hp : RmteKeep p) :
    RmteKeep (h ▸ p) := by subst h; exact hp

open IsaWitness.Std.Kit.Closure in
#prop_gen ArmFull.Functions.AArch64_PendingUnmaskedVirtualInterrupts RmteKeep RmteAuto by
  repeat (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head ArmFull.undefined_bitvector_at; exact rk_undefBV _ _)
    | (ev_head PreSail.undefined_bitvector_at; exact rk_undefBV _ _)
    | (ev_head ArmFull.undefined_bool_at; exact rk_undefBool _ _)
    | (ev_head PreSail.undefined_bool_at; exact rk_undefBool _ _)
    | (ev_head ArmFull.undefined_int_at; exact rk_undefInt _ _)
    | (ev_head PreSail.undefined_int_at; exact rk_undefInt _ _)
    | (ev_head ArmFull.undefined_nat_at; exact rk_undefNat _ _)
    | (ev_head PreSail.undefined_nat_at; exact rk_undefNat _ _)
    | (ev_head Bind.bind; refine rk_bind _ _ ?_ (fun _ => ?_))
    | (ev_head Pure.pure; exact rk_pure _)
    | (ev_head ite; refine rk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head dite; refine rk_dite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Functor.map; refine rk_map _ _ ?_)
    | (ev_head Eq.ndrec_symm; refine rk_cast _ _ ?_)
    | (ev_head ArmFull.readReg; exact rk_readReg _)
    | (ev_head PreSail.readReg; exact rk_readReg _)
    | (ev_head ArmFull.occLabel; exact rk_occLabel _)
    | (ev_head PreSail.occLabel; exact rk_occLabel _)
    | (ev_head PreSail.chooseAt; exact rk_chooseAt _ _)
    | (ev_head PreSail.choose; exact rk_choose _)
    | (ev_head ArmFull.assert; exact rk_assert _ _)
    | (ev_head PreSail.assert; exact rk_assert _ _)
    | (ev_head EStateM.throw; exact rk_throw _)
    | (ev_head MonadExcept.throw; exact rk_throw _)
    | (ev_head MonadExceptOf.throw; exact rk_throw _)
    | ev_casesOn
    | ev_cases
    | ev_known_i RmteAuto
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

open IsaWitness.Std.Kit.Closure in
#prop_gen ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts RmteKeep RmteAuto by
  repeat (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head ArmFull.undefined_bitvector_at; exact rk_undefBV _ _)
    | (ev_head PreSail.undefined_bitvector_at; exact rk_undefBV _ _)
    | (ev_head ArmFull.undefined_bool_at; exact rk_undefBool _ _)
    | (ev_head PreSail.undefined_bool_at; exact rk_undefBool _ _)
    | (ev_head ArmFull.undefined_int_at; exact rk_undefInt _ _)
    | (ev_head PreSail.undefined_int_at; exact rk_undefInt _ _)
    | (ev_head ArmFull.undefined_nat_at; exact rk_undefNat _ _)
    | (ev_head PreSail.undefined_nat_at; exact rk_undefNat _ _)
    | (ev_head Bind.bind; refine rk_bind _ _ ?_ (fun _ => ?_))
    | (ev_head Pure.pure; exact rk_pure _)
    | (ev_head ite; refine rk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head dite; refine rk_dite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Functor.map; refine rk_map _ _ ?_)
    | (ev_head Eq.ndrec_symm; refine rk_cast _ _ ?_)
    | (ev_head ArmFull.readReg; exact rk_readReg _)
    | (ev_head PreSail.readReg; exact rk_readReg _)
    | (ev_head ArmFull.occLabel; exact rk_occLabel _)
    | (ev_head PreSail.occLabel; exact rk_occLabel _)
    | (ev_head PreSail.chooseAt; exact rk_chooseAt _ _)
    | (ev_head PreSail.choose; exact rk_choose _)
    | (ev_head ArmFull.assert; exact rk_assert _ _)
    | (ev_head PreSail.assert; exact rk_assert _ _)
    | (ev_head EStateM.throw; exact rk_throw _)
    | (ev_head MonadExcept.throw; exact rk_throw _)
    | (ev_head MonadExceptOf.throw; exact rk_throw _)
    | ev_casesOn
    | ev_cases
    | ev_known_i RmteAuto
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem pendingPhysical_rmte (mask : BitVec 3) :
    Preserves rmte (AArch64_PendingUnmaskedPhysicalInterrupts mask) :=
  (rmteKeep_iff _).1 (RmteAuto.ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts mask)

theorem pendingVirtual_rmte (mask : BitVec 3) :
    Preserves rmte (AArch64_PendingUnmaskedVirtualInterrupts mask) :=
  (rmteKeep_iff _).1 (RmteAuto.ArmFull.Functions.AArch64_PendingUnmaskedVirtualInterrupts mask)

private theorem same_refl' (a : State) : Same a a := ⟨rfl, rfl, rfl, rfl⟩
private theorem same_trans' {a b c : State} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private def FalseFrame (s : State) (action : SailM Bool) : Prop :=
  ∀ t, action s = .ok false t → Same s t

private theorem falseFrame_bind {α : Type} {s : State} {x : SailM α} {next : α → SailM Bool}
    (frame : ∀ a t, x s = .ok a t → Same s t)
    (tail : ∀ a t, Same s t → FalseFrame t (next a)) : FalseFrame s (x >>= next) := by
  intro t success
  obtain ⟨a, u, head, rest⟩ := UserView.bind_ok success
  have same := frame a u head
  exact same_trans' same (tail a u same t rest)

private theorem falseFrame_bind_a64 {α : Type} {s : State} {x : SailM α} {next : α → SailM Bool}
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (frame : ∀ a t, x s = .ok a t → Same s t)
    (tail : ∀ a t, t.regs.PSTATE.nRW = 0#1 → FalseFrame t (next a)) : FalseFrame s (x >>= next) :=
  falseFrame_bind frame fun a t same => tail a t (by rw [same.1]; exact a64)

private theorem falseFrame_bindv {α : Type} {s : State} {x : SailM α} {next : α → SailM Bool}
    {a : α}
    (result : x s = .ok a s) (tail : FalseFrame s (next a)) : FalseFrame s (x >>= next) := by
  intro t found
  have h : next a s = .ok false t := by
    simpa only [bind, EStateM.bind, result] using found
  exact tail t h

private theorem draw_frame (n : Nat) (s : State) {b : Bool} {t : State}
    (found : (do let l ← PreSail.occLabel n; (undefined_bool_at l () : SailM Bool)) s = .ok b t) :
    Same s t := by
  obtain ⟨_, u, result, same⟩ := draw_keeps n s
  rw [result] at found
  exact (EStateM.Result.ok.inj found).2 ▸ same

private theorem read_frame {α : Type} (r : RegisterRef Regs α) (s : State) {a : α} {t : State}
    (found : (readReg r : SailM α) s = .ok a t) : Same s t := by
  change PreSail.readReg r s = _ at found
  rw [PreSail.readReg_apply] at found
  exact (EStateM.Result.ok.inj found).2 ▸ ⟨rfl, rfl, rfl, rfl⟩

private theorem true_result_ne_false {α : Type} {x : SailM α} {s t : State}
    (found : (x >>= fun _ => pure true) s = .ok false t) : False := by
  obtain ⟨_, _, _, impossible⟩ := UserView.bind_ok found
  simp [pure, EStateM.pure] at impossible

/-- If the AArch64 pending-interrupt check returns false, only choice occurrences may advance. -/
theorem takePending_false_same {req : InterruptReq} {s t : State}
    (a64 : s.regs.PSTATE.nRW = 0#1) (outcome : TakePendingInterrupts req s = .ok false t) :
    Same s t := by
  have frame : FalseFrame s (TakePendingInterrupts req) := by
    unfold TakePendingInterrupts
    repeat (refine falseFrame_bind_a64 (by assumption) (fun _ _ h => draw_frame _ _ h) fun _ _ _ =>
            ?_)
    rename_i start hn
    rcases usingAArch32_nrw0 start hn with mode | ⟨message, mode⟩
    · refine falseFrame_bindv mode ?_
      simp only [Bool.false_eq_true, ite_false]
      repeat (refine falseFrame_bind (fun _ _ h => read_frame _ _ h) fun _ _ _ => ?_)
      refine falseFrame_bind (fun value u h => ?_) fun v _ _ => ?_
      · simpa only [Same, rmte, Prod.mk.injEq] using
          success_projection rmte _ (pendingVirtual_rmte _) _ _ _ h
      repeat (refine falseFrame_bind (fun _ _ h => read_frame _ _ h) fun _ _ _ => ?_)
      refine falseFrame_bind (fun value u h => ?_) fun p _ _ => ?_
      · simpa only [Same, rmte, Prod.mk.injEq] using
          success_projection rmte _ (pendingPhysical_rmte _) _ _ _ h
      generalize (if (!req.take_SE) = true then false else p.fst) = SE
      generalize (if (!req.take_FIQ) = true then false else p.2.snd) = FIQ
      generalize (if (!req.take_IRQ) = true then false else p.2.fst) = IRQ
      generalize (if (!req.take_vSE) = true then false else v.fst) = vSE
      generalize (if (!req.take_vFIQ) = true then false else v.2.snd) = vFIQ
      generalize (if (!req.take_vIRQ) = true then false else v.2.fst) = vIRQ
      cases SE <;> cases FIQ <;> cases IRQ <;> cases vSE <;> cases vFIQ <;> cases vIRQ <;>
        simp only [Bool.or_true, Bool.true_or, Bool.or_false, ite_true, ite_false,
          Bool.false_eq_true, pure_bind, bind_assoc]
      all_goals first
        | (intro t h; exact (EStateM.Result.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩)
        | (intro t h
           repeat' (first | obtain ⟨_, _, _, h⟩ := UserView.bind_ok h)
           split at h <;> exact (true_result_ne_false h).elim)
    · intro t h
      simp only [bind, EStateM.bind, mode] at h
      cases h
  exact frame t outcome

theorem takePending_false_pres {P : State → Prop} {req : InterruptReq} {s t : State}
    (transport : ∀ a b, Same a b → P a → P b)
    (a64 : s.regs.PSTATE.nRW = 0#1) (entry : P s)
    (outcome : TakePendingInterrupts req s = .ok false t) : P t :=
  transport s t (takePending_false_same a64 outcome) entry

theorem takePending_false_stepReady {req : InterruptReq} {s t : State} (entry : StepReady s)
    (outcome : TakePendingInterrupts req s = .ok false t) : StepReady t :=
  stepReady_of_same (takePending_false_same entry.user.aarch64 outcome) entry

end IsaWitness.Std.UserView
end
