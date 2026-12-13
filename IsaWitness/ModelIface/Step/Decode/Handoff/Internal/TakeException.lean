/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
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
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Unconditional AArch64 `AArch64_TakeException` leaf theorems for `hDec at EL0`:
from any AArch64 state (`PSTATE.nRW = 0#1`) with `BttNotReset`, `AArch64_TakeException`
never returns `.ok`, preserves `BttNotReset` on every outcome (including model errors),
and raises only `Error_ExceptionTaken ()` on any architectural `.User` error. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PostExcOK {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match r with
  | .ok _ t => BttNotReset t.regs ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) t => e = .Error_ExceptionTaken () ∧ BttNotReset t.regs
  | .error _ t => BttNotReset t.regs

def KeepsPostExc {α : Type} (m : SailM α) : Prop :=
  ∀ s, BttNotReset s.regs → s.regs.PSTATE.nRW = 0#1 → PostExcOK (m s)

theorem pe_pure {α : Type} (a : α) : KeepsPostExc (pure a) := fun _ hb hn => ⟨hb, hn⟩

theorem pe_bind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : KeepsPostExc x) (hk : ∀ a, KeepsPostExc (k a)) : KeepsPostExc (x >>= k) := by
  intro s hb hn
  have h1 := hx s hb hn
  change PostExcOK (EStateM.bind x k s)
  cases ox : x s with
  | ok a t => rw [ox] at h1; simpa only [EStateM.bind, ox] using hk a t h1.1 h1.2
  | error e t => rw [ox] at h1; cases e <;> simpa only [EStateM.bind, ox, PostExcOK] using h1

theorem pe_readPState_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, p.nRW = 0#1 → KeepsPostExc (k p)) :
    KeepsPostExc (readReg Register.PSTATE >>= k) :=
  fun s hb hn => hk s.regs.PSTATE hn s hb hn

theorem pe_read {α : Type} (r : RegisterRef Regs α) : KeepsPostExc (readReg r : SailM α) :=
  fun _ hb hn => ⟨hb, hn⟩

theorem pe_write {α : Type} (r : RegisterRef Regs α) (v : α)
    (hbtt : ∀ regs, (r.set v regs).Branchtypetaken = regs.Branchtypetaken)
    (hnrw : ∀ regs, (r.set v regs).PSTATE.nRW = regs.PSTATE.nRW) :
    KeepsPostExc (writeReg r v : SailM PUnit) := by
  intro s hb hn
  change BttNotReset (r.set v s.regs) ∧ (r.set v s.regs).PSTATE.nRW = 0#1
  unfold BttNotReset; rw [hbtt, hnrw]; exact ⟨hb, hn⟩

theorem pe_writePState (v : ProcState) (hn : v.nRW = 0#1) :
    KeepsPostExc (writeReg Register.PSTATE v : SailM PUnit) :=
  fun _ hb _ => ⟨hb, hn⟩

theorem pe_throwNonUser {α : Type} (e : Sail.Error exception)
    (h : ∀ u, e ≠ .User u) : KeepsPostExc (throw e : SailM α) := by
  intro s hb _
  cases e with
  | User u => exact False.elim (h u rfl)
  | _ => exact hb

theorem pe_occLabel (site : Nat) : KeepsPostExc (ArmFull.occLabel site : SailM ChoiceLabel) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_occLabel_pre (site : Nat) : KeepsPostExc (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_logEvent (ev : Event) : KeepsPostExc (PreSail.logEvent ev : SailM Unit) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_chooseAt (q : Primitive) (l : ChoiceLabel) : KeepsPostExc
    (PreSail.chooseAt q l : SailM q.reflect) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_undefBV (l : ChoiceLabel) (n : Nat) : KeepsPostExc
    (PreSail.undefined_bitvector_at l n : SailM (BitVec n)) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_undefBool (l : ChoiceLabel) (u : Unit) : KeepsPostExc
    (PreSail.undefined_bool_at l u : SailM Bool) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_undefInt (l : ChoiceLabel) (u : Unit) : KeepsPostExc
    (PreSail.undefined_int_at l u : SailM Int) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_undefNat (l : ChoiceLabel) (u : Unit) : KeepsPostExc
    (PreSail.undefined_nat_at l u : SailM Nat) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_writeByte (addr : Nat) (v : BitVec 8) : KeepsPostExc
    (PreSail.writeByte addr v : SailM PUnit) :=
  fun _ hb hn => ⟨hb, hn⟩
theorem pe_assert (g : Bool) (m : String) : KeepsPostExc (ArmFull.assert g m) := by
  intro s hb hn
  cases g
  · simpa only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ite_false, throw, throwThe,
      MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, PostExcOK] using hb
  · exact ⟨hb, hn⟩
theorem pe_throwExc {α : Type} : KeepsPostExc
    (ArmFull.sailThrow (.Error_ExceptionTaken ()) : SailM α) :=
  fun _ hb _ => ⟨rfl, hb⟩
theorem pe_hint (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    KeepsPostExc (Hint_Branch b) := fun _ _ hn => ⟨hb, hn⟩
theorem pe_endOfInstruction : KeepsPostExc (EndOfInstruction ()) :=
  fun _ hb _ => ⟨rfl, hb⟩
theorem pe_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → KeepsPostExc a) (hb : ¬ p → KeepsPostExc b) : KeepsPostExc (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem pe_dite {α : Type} {p : Prop} {inst : Decidable p} {a : p → SailM α} {b : ¬ p → SailM α}
    (ha : ∀ h, KeepsPostExc (a h)) (hb : ∀ h, KeepsPostExc (b h)) : KeepsPostExc
        (@dite _ p inst a b) :=
      by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem pe_pick {α : Type} (l : ChoiceLabel) (vs : List α) : KeepsPostExc
    (PreSail.internal_pick_at l vs : SailM α) := by
  cases vs with
  | nil => intro s hb _; exact hb
  | cons hd tl =>
    show KeepsPostExc (PreSail.chooseAt (.fin tl.length) l >>= fun i => pure ((hd :: tl).get i))
    exact pe_bind (pe_chooseAt _ _) fun _ => pe_pure _
theorem pe_range (l : ChoiceLabel) (lo hi : Int) : KeepsPostExc
    (PreSail.undefined_range_at l lo hi : SailM Int) :=
  by
  intro s hb hn
  unfold PreSail.undefined_range_at
  split
  · exact pe_bind (pe_chooseAt _ _) (fun _ => pe_pure _) s hb hn
  · exact hb
theorem pe_map {α β : Type} (f : α → β) (m : SailM α) (hm : KeepsPostExc m) : KeepsPostExc
    (f <$> m) :=
  pe_bind hm (fun a => pe_pure (f a))
theorem pe_cast {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : KeepsPostExc m) :
    KeepsPostExc (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by cases h; exact hm
theorem pe_forM {σ : Type} (xs : List σ) (f : σ → SailM PUnit) (hf : ∀ x, KeepsPostExc (f x)) :
    KeepsPostExc (xs.forM f) := by
  induction xs with
  | nil => exact pe_pure _
  | cons x xs ih => exact pe_bind (hf x) (fun _ => ih)
theorem pe_forIn {σ β : Type} (xs : List σ) (init : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ x b, KeepsPostExc (f x b)) : KeepsPostExc (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pe_pure _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    exact pe_bind (hf x init) fun r => by
      cases r with
      | done _ => exact pe_pure _
      | yield _ => exact ih _
theorem pe_while {σ : Type} (fuel : Nat) (cond : σ → SailM Bool) (init : σ) (body : σ → SailM σ)
    (hc : ∀ x, KeepsPostExc (cond x)) (hb : ∀ x, KeepsPostExc (body x)) :
    KeepsPostExc (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    intro s hbt _
    simpa only [sailWhileFuelM, loopFuelExhausted, monadLift, MonadLiftT.monadLift,
                MonadLift.monadLift,
      throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, PostExcOK] using hbt
  | succ n ih =>
    unfold sailWhileFuelM
    exact pe_bind (hc init) fun b => by
      cases b
      · exact pe_pure init
      · exact pe_bind (hb init) fun next => ih next
theorem pe_intLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, KeepsPostExc (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    KeepsPostExc (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact pe_bind (hb idx mem v) fun r => by
      cases r with
      | done _ => exact pe_pure _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact pe_pure _
theorem pe_intForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, KeepsPostExc (body i v)) :
    KeepsPostExc (forIn range init body) :=
  pe_intLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

def PostExcMERes {ε α : Type}
    (r : EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ ε) α)) :
        Prop :=
  match r with
  | .ok (.error (.inl (.User e))) t => e = .Error_ExceptionTaken () ∧ BttNotReset t.regs
  | .ok (.error (.inl _)) t => BttNotReset t.regs
  | .ok _ t => BttNotReset t.regs ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) t => e = .Error_ExceptionTaken () ∧ BttNotReset t.regs
  | .error _ t => BttNotReset t.regs

def PostExcME {ε α : Type} (action : SailME ε α) : Prop :=
  ∀ s, BttNotReset s.regs → s.regs.PSTATE.nRW = 0#1 → PostExcMERes (action s)

theorem pe_pureME {ε α : Type} (a : α) : PostExcME (pure a : SailME ε α) := fun _ hb hn => ⟨hb, hn⟩
theorem pe_throwME {ε α : Type} (e : ε) : PostExcME
    (SailME.throw e : SailME ε α) := fun _ hb hn => ⟨hb, hn⟩
theorem pe_bindME {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (hx : PostExcME x) (hk : ∀ a, PostExcME (k a)) : PostExcME (x >>= k) := by
  intro s hb hn
  have h1 := hx s hb hn
  change PostExcMERes (EStateM.bind x (ExceptT.bindCont k) s)
  cases ox : x s with
  | ok res t =>
    rw [ox] at h1
    cases res with
    | error err =>
      cases err with
      | inl e => cases e <;> simpa only
          [EStateM.bind, ox, ExceptT.bindCont, pure, EStateM.pure, PostExcMERes] using h1
      | inr v => simpa only [EStateM.bind, ox, ExceptT.bindCont, pure, EStateM.pure,
                             PostExcMERes] using h1
    | ok a => simpa only [EStateM.bind, ox, ExceptT.bindCont] using hk a t h1.1 h1.2
  | error e t =>
    rw [ox] at h1
    cases e <;> simpa only [EStateM.bind, ox, PostExcMERes] using h1
theorem pe_liftME {ε α : Type} (x : SailM α) (hx : KeepsPostExc x) :
    PostExcME (liftM x : SailME ε α) := by
  intro s hb hn
  have h1 := hx s hb hn
  change PostExcMERes (EStateM.bind x (fun a => pure (Except.ok a)) s)
  cases ox : x s with
  | ok a t => rw [ox] at h1; simpa only
      [EStateM.bind, ox, pure, EStateM.pure, PostExcMERes, PostExcOK] using h1
  | error e t => rw [ox] at h1; cases e <;> simpa only [EStateM.bind, ox, PostExcMERes, PostExcOK]
      using h1
theorem pe_iteME {ε α : Type} {p : Prop} {inst : Decidable p} {a b : SailME ε α}
    (ha : p → PostExcME a) (hb : ¬ p → PostExcME b) : PostExcME (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem pe_diteME {ε α : Type} {p : Prop} {inst : Decidable p} {a : p → SailME ε α}
    {b : ¬ p → SailME ε α}
    (ha : ∀ h, PostExcME (a h)) (hb : ∀ h, PostExcME (b h)) : PostExcME (@dite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem pe_castME {ε γ β : Type} {a b : γ} (m : SailME ε β) (h : b = a) (hm : PostExcME m) :
    PostExcME (@Eq.ndrec_symm γ a (fun _ => SailME ε β) m b h) := by cases h; exact hm
theorem pe_whileME {ε σ : Type} (fuel : Nat) (cond : σ → SailME ε Bool) (init : σ)
    (body : σ → SailME ε σ)
    (hc : ∀ x, PostExcME (cond x)) (hb : ∀ x, PostExcME (body x)) :
    PostExcME (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    intro s hbt _
    simpa only [sailWhileFuelM, loopFuelExhausted, monadLift, MonadLiftT.monadLift,
                MonadLift.monadLift,
      ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, throw, throwThe,
          MonadExcept.throw,
      MonadExceptOf.throw, EStateM.throw, pure, EStateM.pure, PostExcMERes] using hbt
  | succ n ih =>
    unfold sailWhileFuelM
    exact pe_bindME (hc init) fun b => by
      cases b
      · exact pe_pureME init
      · exact pe_bindME (hb init) fun next => ih next
theorem pe_mapME {ε α β : Type} (f : α → β) (m : SailME ε α) (hm : PostExcME m) :
    PostExcME (f <$> m) := pe_bindME hm (fun a => pe_pureME (f a))
theorem pe_intLoopME {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, PostExcME (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    PostExcME (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact pe_bindME (hb idx mem v) fun r => by
      cases r with
      | done _ => exact pe_pureME _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact pe_pureME _
theorem pe_intForInME {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, PostExcME (body i v)) :
    PostExcME (forIn range init body) :=
  pe_intLoopME range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)
theorem pe_runSME {α : Type} (action : SailME α α) (h : PostExcME action) :
    KeepsPostExc (SailME.run action) := by
  intro s hb hn
  have hr := h s hb hn
  change PostExcOK (PreSail.PreSailME.run action s)
  unfold PreSail.PreSailME.run
  change PostExcOK (EStateM.bind action _ s)
  cases ox : action s with
  | ok res t =>
    rw [ox] at hr
    rcases res with (err | v) | v
    · cases err with
      | User e =>
        simpa only [EStateM.bind, ox, sailThrow, PreSail.sailThrow, throw, throwThe,
          MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, PostExcOK, PostExcMERes] using hr
      | _ =>
        simpa only [EStateM.bind, ox, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw,
          EStateM.throw, PostExcOK, PostExcMERes] using hr
    · simpa only [EStateM.bind, ox, pure, EStateM.pure, PostExcOK, PostExcMERes] using hr
    · simpa only [EStateM.bind, ox, pure, EStateM.pure, PostExcOK, PostExcMERes] using hr
  | error e t =>
    rw [ox] at hr
    cases e <;> simpa only [EStateM.bind, ox, PostExcOK, PostExcMERes] using hr

namespace PEAuto
theorem EndOfInstruction : ∀ u, KeepsPostExc (ArmFull.Functions.EndOfInstruction u) :=
  fun _ => pe_endOfInstruction
theorem TakeUnmaskedPhysicalSErrorInterrupts :
    ∀ req, KeepsPostExc (ArmFull.Functions.TakeUnmaskedPhysicalSErrorInterrupts req) := by
  intro req s hb hn
  obtain ⟨noU, hrmte⟩ := IsaWitness.Std.Exception.Iesb.serror_preserves_of_a64 req s hn
  cases ox : ArmFull.Functions.TakeUnmaskedPhysicalSErrorInterrupts req s with
  | ok a t =>
    rw [ox] at hrmte
    have hregs : t.regs = s.regs := congrArg Prod.fst hrmte
    exact ⟨by unfold BttNotReset; rw [hregs]; exact hb, by rw [hregs]; exact hn⟩
  | error e t =>
    cases e with
    | User u => exact False.elim (noU u t ox)
    | _ =>
      rw [ox] at hrmte
      have hregs : t.regs = s.regs := congrArg Prod.fst hrmte
      simpa only [PostExcOK, BttNotReset, hregs] using hb
end PEAuto

open Lean Elab Tactic in
local elab "ev_read_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsPostExc do failure
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let args := m.getAppArgs
  let some lhs := args[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf
      ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure
  evalTactic (← `(tactic| refine pe_readPState_bind _ (fun _ _ => ?_)))

local macro "pe_steps" : tactic => `(tactic| repeat' (first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_read_pstate_bind
  | (ev_head Bind.bind; refine pe_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine pe_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine pe_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pe_pure _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact pe_read _)
  | (ev_head ArmFull.readReg; exact pe_read _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl) | (refine pe_writePState _ ?_; first | assumption | rfl))
  | (ev_head ArmFull.writeReg; first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl) | (refine pe_writePState _ ?_; first | assumption | rfl))
  | (ev_head ArmFull.occLabel; exact pe_occLabel _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact pe_occLabel_pre _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact pe_logEvent _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact pe_chooseAt _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact pe_undefBV _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact pe_undefBool _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact pe_undefInt _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact pe_undefNat _ _)
  | (ev_head ArmFull.undefined_bitvector_at; exact pe_undefBV _ _)
  | (ev_head ArmFull.undefined_bool_at; exact pe_undefBool _ _)
  | (ev_head ArmFull.undefined_int_at; exact pe_undefInt _ _)
  | (ev_head ArmFull.undefined_nat_at; exact pe_undefNat _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact pe_writeByte _ _)
  | (ev_head ArmFull.assert; exact pe_assert _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact pe_assert _ _)
  | (ev_head MonadExcept.throw; exact pe_throwNonUser _ (fun _ h => by cases h))
  | (ev_head MonadExceptOf.throw; exact pe_throwNonUser _ (fun _ h => by cases h))
  | (ev_head EStateM.throw; exact pe_throwNonUser _ (fun _ h => by cases h))
  | (ev_head ArmFull.sailThrow; exact pe_throwExc)
  | (ev_head ArmFull.Functions.Hint_Branch; refine pe_hint _ (by intro h; cases h))
  | (ev_head ArmFull.internal_pick_at; exact pe_pick _ _)
  | (ev_head ArmFull.undefined_range_at; exact pe_range _ _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact pe_pick _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact pe_range _ _ _)
  | (ev_head Functor.map; refine pe_map _ _ ?_)
  | (ev_head Eq.ndrec_symm; refine pe_cast _ _ ?_)
  | (ev_head List.forM; refine pe_forM _ _ (fun _ => ?_))
  | (ev_head ForIn.forIn; first | (refine pe_intForIn _ _ _ (fun _ _ => ?_)) | (refine pe_forIn _ _ _ (fun _ _ => ?_)))
  | (ev_head ArmFull.sailWhileFuelM; refine pe_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head IntRange.forIn'.loop; refine pe_intLoop _ _ (fun _ _ _ => ?_) _ _ _)
  | (ev_head ArmFull.SailME.run; refine pe_runSME _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine pe_runSME _ ?_)
  | (ev_head Bind.bind; refine pe_bindME ?_ (fun _ => ?_))
  | (ev_head ite; refine pe_iteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine pe_diteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pe_pureME _)
  | (ev_head ArmFull.SailME.throw; exact pe_throwME _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact pe_throwME _)
  | (ev_head MonadLiftT.monadLift; refine pe_liftME _ ?_)
  | (ev_head MonadLift.monadLift; refine pe_liftME _ ?_)
  | (ev_head liftM; refine pe_liftME _ ?_)
  | (ev_head Eq.ndrec_symm; refine pe_castME _ _ ?_)
  | (ev_head ArmFull.sailWhileFuelM; refine pe_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine pe_mapME _ _ ?_)
  | (ev_head ForIn.forIn; refine pe_intForInME _ _ _ (fun _ _ => ?_))
  | ev_casesOn
  | ev_cases
  | ev_known IsaWitness.Std.UserView.Decode.PEAuto
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])
  | assumption
  | rfl
  | decide))

open Lean Elab Command in
local elab "#pe_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| pe_steps)
  propGenRun root (mkIdent `IsaWitness.Std.UserView.Decode.KeepsPostExc)
    (mkIdent `IsaWitness.Std.UserView.Decode.PEAuto) script 0 none

#pe_gen ArmFull.Functions.SPSR_set
#pe_gen ArmFull.Functions.ELR_set__1
#pe_gen ArmFull.Functions.SCTLR_read__1
#pe_gen ArmFull.Functions.VBAR_read__1
#pe_gen ArmFull.Functions.BRBEBranch
#pe_gen ArmFull.Functions.SPEBranch
#pe_gen ArmFull.Functions.UpdateEDSCRFields
#pe_gen ArmFull.Functions.AArch64_ReportException
#pe_gen ArmFull.Functions.ResetSVEState
#pe_gen ArmFull.Functions.MaybeZeroSVEUppers
#pe_gen ArmFull.Functions.AArch64_MaybeZeroRegisterUppers
#pe_gen ArmFull.Functions.RestoreTransactionCheckpointParameterised
#pe_gen ArmFull.Functions.GetPSRFromPSTATE
#pe_gen ArmFull.Functions.BRBEException
#pe_gen ArmFull.Functions.GetCurrentEXLOCKEN
#pe_gen ArmFull.Functions.InsertIESBBeforeException
#pe_gen ArmFull.Functions.undefined_TMFailure
#pe_gen ArmFull.Functions.HaveBRBExt
#pe_gen ArmFull.Functions.HaveBTIExt
#pe_gen ArmFull.Functions.HaveDoubleFaultExt
#pe_gen ArmFull.Functions.HaveFeatNMI
#pe_gen ArmFull.Functions.HaveGCS
#pe_gen ArmFull.Functions.HaveIESB
#pe_gen ArmFull.Functions.HaveMTEExt
#pe_gen ArmFull.Functions.HaveNV2Ext
#pe_gen ArmFull.Functions.HaveNVExt
#pe_gen ArmFull.Functions.HavePANExt
#pe_gen ArmFull.Functions.HaveSME
#pe_gen ArmFull.Functions.HaveSSBSExt
#pe_gen ArmFull.Functions.HaveTME
#pe_gen ArmFull.Functions.HaveUAOExt

theorem branchTo_pe {k_N : Nat} (target : BitVec k_N) (b : BranchType)
    (hb : b ≠ BranchType.BranchType_RESET) (c : Bool) :
    KeepsPostExc (BranchTo target b c) := by
  unfold BranchTo
  refine pe_bind (pe_hint b hb) fun _ => ?_
  pe_steps

theorem failTransaction1_pe (f : TMFailure) (c b : Bool) (r : BitVec 15) :
    KeepsPostExc (ArmFull.Functions.FailTransaction__1 f c b r) := by
  unfold ArmFull.Functions.FailTransaction__1
  repeat' (first
    | (ev_head ArmFull.Functions.BranchTo; refine branchTo_pe _ _ (by intro h; cases h) _)
    | pe_steps)

theorem failTransaction_pe (f : TMFailure) (c : Bool) :
    KeepsPostExc (ArmFull.Functions.FailTransaction f c) := by
  unfold ArmFull.Functions.FailTransaction
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction__1; exact failTransaction1_pe _ _ _ _)
    | pe_steps)

theorem halt1_pe (r : BitVec 6) (a : Bool) :
    KeepsPostExc (ArmFull.Functions.Halt__1 r a) := by
  unfold ArmFull.Functions.Halt__1
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | pe_steps)

theorem halt_pe (r : BitVec 6) :
    KeepsPostExc (ArmFull.Functions.Halt r) := by
  unfold ArmFull.Functions.Halt
  repeat' (first
    | (ev_head ArmFull.Functions.Halt__1; exact halt1_pe _ _)
    | pe_steps)

theorem checkExceptionCatch_pe (e : Bool) :
    KeepsPostExc (ArmFull.Functions.CheckExceptionCatch e) := by
  unfold ArmFull.Functions.CheckExceptionCatch
  repeat' (first
    | (ev_head ArmFull.Functions.Halt; exact halt_pe _)
    | pe_steps)

theorem takeExceptionInDebugState_pe (el : BitVec 2) (rec : ExceptionRecord) :
    KeepsPostExc (ArmFull.Functions.AArch64_TakeExceptionInDebugState el rec) := by
  unfold ArmFull.Functions.AArch64_TakeExceptionInDebugState
  repeat' (first
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | pe_steps)

theorem takeException_pe (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    KeepsPostExc (ArmFull.Functions.AArch64_TakeException el rec ret off) := by
  unfold ArmFull.Functions.AArch64_TakeException
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | ev_read_pstate_bind
    | (ev_head Bind.bind; refine pe_bind ?_ (fun _ => ?_))
    | (ev_head ite; refine pe_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head dite; refine pe_dite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact pe_pure _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact pe_read _)
    | (ev_head ArmFull.readReg; exact pe_read _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl) | (refine pe_writePState _ ?_; first | assumption | rfl))
    | (ev_head ArmFull.writeReg; first | exact pe_write _ _ (fun _ => rfl) (fun _ => rfl) | (refine pe_writePState _ ?_; first | assumption | rfl))
    | (ev_head ArmFull.occLabel; exact pe_occLabel _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact pe_occLabel_pre _)
    | (ev_head ArmFull.undefined_bitvector_at; exact pe_undefBV _ _)
    | (ev_head ArmFull.undefined_bool_at; exact pe_undefBool _ _)
    | (ev_head ArmFull.undefined_int_at; exact pe_undefInt _ _)
    | (ev_head ArmFull.assert; exact pe_assert _ _)
    | (ev_head ArmFull.Functions.BranchTo; refine branchTo_pe _ _ (by intro h; cases h) _)
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState; exact takeExceptionInDebugState_pe _ _)
    | (ev_head ArmFull.Functions.TakeUnmaskedPhysicalSErrorInterrupts; exact PEAuto.TakeUnmaskedPhysicalSErrorInterrupts _)
    | (ev_head ArmFull.Functions.CheckExceptionCatch; exact checkExceptionCatch_pe _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact PEAuto.EndOfInstruction _)
    | (ev_head ArmFull.Functions.FailTransaction; exact failTransaction_pe _ _)
    | ev_casesOn
    | ev_cases
    | ev_known IsaWitness.Std.UserView.Decode.PEAuto
    | assumption
    | rfl)

def NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s v t, m s ≠ .ok v t

theorem noOk_bind_right {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := by
  intro s v t h
  change EStateM.bind x k s = .ok v t at h
  cases ox : x s with
  | ok a u => rw [EStateM.bind, ox] at h; exact hk a u v t h
  | error e u => rw [EStateM.bind, ox] at h; cases h

theorem noOk_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → NoOk a) (hb : ¬ p → NoOk b) : NoOk (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h

theorem noOk_endOfInstruction : NoOk (EndOfInstruction ()) := by
  intro s v t h
  simp [EndOfInstruction, sailThrow, PreSail.sailThrow, EStateM.throw] at h

theorem takeExceptionInDebugState_noOk (el : BitVec 2) (rec : ExceptionRecord) :
    NoOk (AArch64_TakeExceptionInDebugState el rec) := by
  unfold AArch64_TakeExceptionInDebugState
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem takeException_noOk (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    ∀ s v t, AArch64_TakeException el rec ret off s ≠ .ok v t := by
  change NoOk (AArch64_TakeException el rec ret off)
  unfold AArch64_TakeException
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState; exact takeExceptionInDebugState_noOk _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem takeException_btt_a64 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State) (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    KeepsBtt (AArch64_TakeException el rec ret off) s := by
  intro _
  have h := takeException_pe el rec ret off s hb hn
  cases ox : AArch64_TakeException el rec ret off s with
  | ok v t => exact False.elim (takeException_noOk el rec ret off s v t ox)
  | error e t =>
    rw [ox] at h
    cases e with
    | User _ => simpa only [ox, stateOf, PostExcOK] using h.2
    | _ => simpa only [ox, stateOf, PostExcOK] using h

theorem takeException_user_eq (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State) (e : exception) (t : State)
    (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    e = .Error_ExceptionTaken () ∧ BttNotReset t.regs := by
  have hp := takeException_pe el rec ret off s hb hn
  rw [h] at hp
  exact hp

theorem takeException_resultOK_of_noME (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hb : BttNotReset s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (noME : NoME (AArch64_TakeException el rec ret off) s) :
    ResultOK (AArch64_TakeException el rec ret off s) := by
  cases ox : AArch64_TakeException el rec ret off s with
  | ok v t => exact False.elim (takeException_noOk el rec ret off s v t ox)
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨he, hbt⟩ := takeException_user_eq el rec ret off s u t hb hn ox
      exact ⟨Or.inr (congrArg Sail.Error.User he), hbt⟩
    | _ =>
      rcases (noME_iff.1 noME) _ t ox with ⟨_, he⟩
      cases he

end IsaWitness.Std.UserView.Decode

end
