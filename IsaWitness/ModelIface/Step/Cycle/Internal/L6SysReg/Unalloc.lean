/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.Tactic
import Lean
import IsaWitness.ModelIface.Core.Tools.Replay

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

/-! ## `SailME Unit` (`GTME` & linear `PsOrGTME`) head-only combinators -/

/-- Strong trap premise: `AArch64_SystemAccessTrap` throws `Error_ExceptionTaken` into `E`. -/
def SysTrapExc (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ (target : BitVec 2) (ec : Int),
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    ∀ u, ExecInvW W sX u →
      ∃ final, AArch64_SystemAccessTrap target ec u =
        .error (.User (.Error_ExceptionTaken ())) final ∧ E final

theorem sysTrapOk_of_exc {W : Footprint} {sX : State} {E : State → Prop}
    (h : SysTrapExc W sX E) : SysTrapOk W sX E := by
  intro target ec ht hec u hu
  obtain ⟨final, hrun, hE⟩ := h target ec ht hec u hu
  rw [hrun]
  exact ⟨by decide, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

/-- `GT` lifted to `SailME Unit Unit` via `SailME.run`. -/
def GTME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  GT W sX E (SailME.run m)

/-- Pure `SailME Unit α` that returns `.ok v` without changing regs, mem, or tags. -/
def PsME (W : Footprint) (sX : State) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, ExecInvW W sX s →
    ∃ v t, m s = .ok (.ok v) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

/-- Linear sequential block: either returns `()` preserving regs/mem/tags, or terminates with
an allowed Sail error (e.g. `Error_Undefined`, `Error_ExceptionTaken`) into `ExecW`/`E`. -/
def PsOrGTME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecInvW W sX s →
    (∃ t, m s = .ok (.ok ()) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) ∨
    (∃ e t, m s = .error (.User e) t ∧
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Weak W sX t))

theorem psME_lift {W : Footprint} {sX : State} {α : Type} {m : SailM α}
    (hm : Ps W sX m) : PsME W sX (liftM m : SailME Unit α) := by
  intro s hs
  obtain ⟨v, t, hrun, hr, hm', ht⟩ := hm s hs
  refine ⟨v, t, ?_, hr, hm', ht⟩
  simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    ExceptT.mk, Functor.map, EStateM.map, hrun]

theorem psME_pure {W : Footprint} {sX : State} {α : Type} (a : α) :
    PsME W sX (pure a : SailME Unit α) :=
  fun s _ => ⟨a, s, rfl, rfl, rfl, rfl⟩

theorem psOrGTME_pure {W : Footprint} {sX : State} {E : State → Prop} :
    PsOrGTME W sX E (pure () : SailME Unit Unit) :=
  fun s _ => Or.inl ⟨s, rfl, rfl, rfl, rfl⟩

theorem psOrGTME_throw_undef {W : Footprint} {sX : State} {E : State → Prop} :
    PsOrGTME W sX E (sailThrow (exception.Error_Undefined ()) : SailME Unit Unit) := by
  intro s hs
  refine Or.inr ⟨.Error_Undefined (), s, ?_, by decide, ?_⟩
  · simp only [sailThrow, PreSail.sailThrow, EStateM.throw]
  · simp only [IsExceptionTaken]; exact weakOfInv hs

theorem psOrGTME_trap {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by decide) :
    PsOrGTME W sX E (liftM (AArch64_SystemAccessTrap target ec) : SailME Unit Unit) := by
  intro s hs
  obtain ⟨final, hrun, hE⟩ := hTrap target ec ht hec s hs
  refine Or.inr ⟨.Error_ExceptionTaken (), final, ?_, by decide, ?_⟩
  · simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.mk, Functor.map, EStateM.map, hrun]
  · simp only [IsExceptionTaken, ↓reduceIte]; exact hE

theorem psOrGTME_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {a : SailME Unit α} {k : α → SailME Unit Unit}
    (ha : PsME W sX a) (hk : ∀ v, PsOrGTME W sX E (k v)) :
    PsOrGTME W sX E (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  have htI : ExecInvW W sX t := sI_same s t hr1 hm1 ht1 hs
  have hEq : (a >>= k) s = (k v) t := by
    simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, h1]
  rw [hEq]
  rcases hk v t htI with ⟨u, h2, hr2, hm2, ht2⟩ | h2
  · exact Or.inl ⟨u, h2, hr2.trans hr1, hm2.trans hm1, ht2.trans ht1⟩
  · exact Or.inr h2

theorem psOrGTME_bind_assoc {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    (a : SailME Unit α) (f : α → SailME Unit β) (g : β → SailME Unit Unit)
    (h : PsOrGTME W sX E (a >>= fun x => f x >>= g)) :
    PsOrGTME W sX E ((a >>= f) >>= g) := by
  intro s hs
  have hEq : ((a >>= f) >>= g) s = (a >>= fun x => f x >>= g) s := by
    simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind]
    cases a s with
    | error _ _ => rfl
    | ok r t => cases r <;> rfl
  rw [hEq]; exact h s hs

theorem psOrGTME_bind_pure {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (v : α) (k : α → SailME Unit Unit) (hk : PsOrGTME W sX E (k v)) :
    PsOrGTME W sX E (pure v >>= k) := by
  intro s hs
  have hEq : (pure v >>= k) s = (k v) s := by
    simp only [pure, bind, ExceptT.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
      EStateM.pure, EStateM.bind]
  rw [hEq]; exact hk s hs

theorem psOrGTME_ite_h {W : Footprint} {sX : State} {E : State → Prop}
    (c : Prop) [Decidable c] {a b : SailME Unit Unit}
    (ha : c → PsOrGTME W sX E a) (hb : ¬ c → PsOrGTME W sX E b) :
    PsOrGTME W sX E (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem psOrGTME_bind_ite {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (c : Prop) [Decidable c] {a b : SailME Unit α} {k : α → SailME Unit Unit}
    (ha : c → PsOrGTME W sX E (a >>= k)) (hb : ¬ c → PsOrGTME W sX E (b >>= k)) :
    PsOrGTME W sX E ((if c then a else b) >>= k) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem psOrGTME_have {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (v : α) (k : α → SailME Unit Unit) (hk : PsOrGTME W sX E (k v)) :
    PsOrGTME W sX E (have x := v; k x) := hk

theorem psOrGTME_bind_have {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    (v : α) (f : α → SailME Unit β) (k : β → SailME Unit Unit)
    (hk : PsOrGTME W sX E (f v >>= k)) :
    PsOrGTME W sX E ((have x := v; f x) >>= k) := hk

private theorem bumpsState_mt (xs : List Nat) (s : State) :
    (BtiStep.bumpsState xs s).mem = s.mem ∧ (BtiStep.bumpsState xs s).tags = s.tags := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => exact ih (bumpState x s)

theorem psOrGTME_bind_readPSTATE {W : Footprint} {sX : State} {E : State → Prop}
    (k : ProcState → SailME Unit Unit)
    (hk : ∀ p : ProcState, p.EL = EL0 → PsOrGTME W sX E (k p)) :
    PsOrGTME W sX E ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) := by
  intro s hs
  have hEq : ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) s =
      (k s.regs.PSTATE) s := by
    simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind,
      readReg, PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Register.PSTATE]
  rw [hEq]; exact hk s.regs.PSTATE hs.1.1.1.1.user.el0 s hs

theorem psOrGTME_bind_el2Enabled {W : Footprint} {sX : State} {E : State → Prop}
    (k : Bool → SailME Unit Unit)
    (ht : SimdAccess.el2At sX.regs = true → PsOrGTME W sX E (k true))
    (hf : PsOrGTME W sX E (k false)) :
    PsOrGTME W sX E ((liftM (EL2Enabled ()) : SailME Unit Bool) >>= k) := by
  have hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → PsOrGTME W sX E (k b) := by
    intro b hb; cases b; exact hf; exact ht (hb rfl)
  intro s hs
  obtain ⟨b, t, hrun, hr, hm, ht⟩ := ps_el2Enabled s hs
  have hrun2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hb : b = SimdAccess.el2At s.regs := by rw [hrun] at hrun2; cases hrun2; rfl
  have htI : ExecInvW W sX t := sI_same s t hr hm ht hs
  have hEq : ((liftM (EL2Enabled ()) : SailME Unit Bool) >>= k) s = (k b) t := by
    simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
  rw [hEq]
  rcases hk b (fun h => by rw [← el2At_of_execInvW hs, ← hb]; exact h) t htI with
      ⟨u, h2, hr2, hm2, ht2⟩ | h2
  · exact Or.inl ⟨u, h2, hr2.trans hr, hm2.trans hm, ht2.trans ht⟩
  · exact Or.inr h2

theorem psOrGTME_bind_isInHost {W : Footprint} {sX : State} {E : State → Prop}
    (k : Bool → SailME Unit Unit)
    (ht : SimdAccess.el2At sX.regs = true → PsOrGTME W sX E (k true))
    (hf : PsOrGTME W sX E (k false)) :
    PsOrGTME W sX E ((liftM (IsInHost ()) : SailME Unit Bool) >>= k) := by
  have hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → PsOrGTME W sX E (k b) := by
    intro b hb; cases b; exact hf; exact ht (hb rfl)
  intro s hs
  have hrun := SimdAccess.isInHost_run s hs.1.1.1.1.user.el0
    hs.1.1.1.1.user.noAArch32Above hs.1.1.1.1.user.aa64el0
  have hmt := bumpsState_mt (SimdAccess.hostSites s.regs) s
  have htI : ExecInvW W sX (BtiStep.bumpsState (SimdAccess.hostSites s.regs) s) :=
    sI_same s _ (BtiStep.bumpsState_regs _ _) hmt.1 hmt.2 hs
  have hImpl : SimdAccess.hostAt s.regs = true → SimdAccess.el2At sX.regs = true := by
    intro hb
    rw [← el2At_of_execInvW hs]
    unfold SimdAccess.hostAt at hb
    simp only [Bool.and_eq_true] at hb
    exact hb.1.2
  have hEq : ((liftM (IsInHost ()) : SailME Unit Bool) >>= k) s =
      (k (SimdAccess.hostAt s.regs)) (BtiStep.bumpsState (SimdAccess.hostSites s.regs) s) := by
    simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
  rw [hEq]
  rcases hk (SimdAccess.hostAt s.regs) hImpl _ htI with ⟨u, h2, hr2, hm2, ht2⟩ | h2
  · exact Or.inl ⟨u, h2, hr2.trans (BtiStep.bumpsState_regs _ _), hm2.trans hmt.1, ht2.trans hmt.2⟩
  · exact Or.inr h2

theorem gtme_bind_psOrGT {W : Footprint} {sX : State} {E : State → Prop}
    {a : SailME Unit Unit} {k : Unit → SailME Unit Unit}
    (ha : PsOrGTME W sX E a) (hk : GTME W sX E (k ())) :
    GTME W sX E (a >>= k) := by
  intro s hs
  rcases ha s hs with ⟨t, h1, hr1, hm1, ht1⟩ | ⟨e, t, h1, hok, hpost⟩
  · have htI : ExecInvW W sX t := sI_same s t hr1 hm1 ht1 hs
    have hEq : SailME.run (a >>= k) s = SailME.run (k ()) t := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.run, ExceptT.mk, EStateM.bind, h1]
    rw [hEq]; exact hk t htI
  · have hEq : SailME.run (a >>= k) s = .error (.User e) t := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind,
        ExceptT.run, ExceptT.mk, EStateM.bind, h1]
    rw [hEq]; exact ⟨hok, hpost⟩

/-- Linear composition for Lean's `do`-block `have __do_jp : Unit → SailME Unit Unit` join point! -/
theorem gtme_have_seq {W : Footprint} {sX : State} {E : State → Prop}
    (jp : Unit → SailME Unit Unit) (c : Prop) [Decidable c]
    (a : SailME Unit Unit)
    (ha : c → PsOrGTME W sX E a)
    (hjp : GTME W sX E (jp ())) :
    GTME W sX E (have __do_jp : Unit → SailME Unit Unit := jp;
      if c then (a >>= __do_jp) else __do_jp ()) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact gtme_bind_psOrGT (ha hc) hjp
  · simp only [hc, ↓reduceIte]; exact hjp

theorem gtme_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {a : SailME Unit α} {k : α → SailME Unit Unit}
    (ha : PsME W sX a) (hk : ∀ v, GTME W sX E (k v)) :
    GTME W sX E (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  have htI : ExecInvW W sX t := sI_same s t hr1 hm1 ht1 hs
  have hEq : SailME.run (a >>= k) s = SailME.run (k v) t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, EStateM.bind, h1]
  rw [hEq]; exact hk v t htI

theorem gtme_bind_assoc {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    (a : SailME Unit α) (f : α → SailME Unit β) (g : β → SailME Unit Unit)
    (h : GTME W sX E (a >>= fun x => f x >>= g)) :
    GTME W sX E ((a >>= f) >>= g) := by
  intro s hs
  have hEq : SailME.run ((a >>= f) >>= g) s = SailME.run (a >>= fun x => f x >>= g) s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, EStateM.bind]
    cases a s with
    | error _ _ => rfl
    | ok r t => cases r <;> rfl
  rw [hEq]; exact h s hs

theorem gtme_bind_pure {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (v : α) (k : α → SailME Unit Unit) (hk : GTME W sX E (k v)) :
    GTME W sX E (pure v >>= k) := by
  intro s hs
  have hEq : SailME.run (pure v >>= k) s = SailME.run (k v) s := by
    simp only [SailME.run, PreSail.PreSailME.run, pure, bind, ExceptT.pure, ExceptT.bind,
      ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.pure, EStateM.bind]
  rw [hEq]; exact hk s hs

theorem gtme_ite_h {W : Footprint} {sX : State} {E : State → Prop}
    (c : Prop) [Decidable c] {a b : SailME Unit Unit}
    (ha : c → GTME W sX E a) (hb : ¬ c → GTME W sX E b) :
    GTME W sX E (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem gtme_bind_ite {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (c : Prop) [Decidable c] {a b : SailME Unit α} {k : α → SailME Unit Unit}
    (ha : c → GTME W sX E (a >>= k)) (hb : ¬ c → GTME W sX E (b >>= k)) :
    GTME W sX E ((if c then a else b) >>= k) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem gtme_have {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    (v : α) (k : α → SailME Unit Unit) (hk : GTME W sX E (k v)) :
    GTME W sX E (have x := v; k x) := hk

theorem gtme_bind_have {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    (v : α) (f : α → SailME Unit β) (k : β → SailME Unit Unit)
    (hk : GTME W sX E (f v >>= k)) :
    GTME W sX E ((have x := v; f x) >>= k) := hk

theorem gtme_pure {W : Footprint} {sX : State} {E : State → Prop} :
    GTME W sX E (pure () : SailME Unit Unit) := by
  intro s hs; exact hs.1.1

theorem gtme_throw_undef {W : Footprint} {sX : State} {E : State → Prop} :
    GTME W sX E (sailThrow (exception.Error_Undefined ()) : SailME Unit Unit) := by
  intro s hs
  have hEq : SailME.run (sailThrow (exception.Error_Undefined ()) : SailME Unit Unit) s =
      .error (.User (.Error_Undefined ())) s := by
    simp only [SailME.run, PreSail.PreSailME.run, sailThrow, PreSail.sailThrow,
      ExceptT.run, EStateM.throw, bind, EStateM.bind]
  rw [hEq]
  exact ⟨by decide, by simp only [IsExceptionTaken]; exact weakOfInv hs⟩

theorem gtme_of_gt {W : Footprint} {sX : State} {E : State → Prop}
    {m : SailM Unit} (hm : GT W sX E m) :
    GTME W sX E (liftM m : SailME Unit Unit) := by
  intro s hs
  have h := hm s hs
  have hEq : SailME.run (liftM m : SailME Unit Unit) s = m s := by
    simp only [SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
      bind, EStateM.bind, pure]
    cases m s <;> rfl
  rw [hEq]; exact h

theorem gtme_bind_trap {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by decide)
    (k : Unit → SailME Unit Unit) :
    GTME W sX E ((liftM (AArch64_SystemAccessTrap target ec) : SailME Unit Unit) >>= k) := by
  intro s hs
  obtain ⟨final, hrun, hE⟩ := hTrap target ec ht hec s hs
  have hEq : SailME.run ((liftM (AArch64_SystemAccessTrap target ec) : SailME Unit Unit) >>= k) s =
      .error (.User (.Error_ExceptionTaken ())) final := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
  rw [hEq]
  exact ⟨by decide, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

theorem gtme_bind_readPSTATE {W : Footprint} {sX : State} {E : State → Prop}
    (k : ProcState → SailME Unit Unit)
    (hk : ∀ p : ProcState, p.EL = EL0 → GTME W sX E (k p)) :
    GTME W sX E ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) := by
  intro s hs
  have hEq : SailME.run ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) s =
      SailME.run (k s.regs.PSTATE) s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind,
      readReg, PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Register.PSTATE]
  rw [hEq]; exact hk s.regs.PSTATE hs.1.1.1.1.user.el0 s hs

theorem gtme_bind_el2Enabled {W : Footprint} {sX : State} {E : State → Prop}
    (k : Bool → SailME Unit Unit)
    (ht : SimdAccess.el2At sX.regs = true → GTME W sX E (k true))
    (hf : GTME W sX E (k false)) :
    GTME W sX E ((liftM (EL2Enabled ()) : SailME Unit Bool) >>= k) := by
  have hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GTME W sX E (k b) := by
    intro b hb; cases b; exact hf; exact ht (hb rfl)
  intro s hs
  obtain ⟨b, t, hrun, hr, hm, ht⟩ := ps_el2Enabled s hs
  have hrun2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hb : b = SimdAccess.el2At s.regs := by rw [hrun] at hrun2; cases hrun2; rfl
  have htI : ExecInvW W sX t := sI_same s t hr hm ht hs
  have hEq : SailME.run ((liftM (EL2Enabled ()) : SailME Unit Bool) >>= k) s =
      SailME.run (k b) t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
  rw [hEq]
  exact hk b (fun h => by rw [← el2At_of_execInvW hs, ← hb]; exact h) t htI

theorem gtme_bind_isInHost {W : Footprint} {sX : State} {E : State → Prop}
    (k : Bool → SailME Unit Unit)
    (ht : SimdAccess.el2At sX.regs = true → GTME W sX E (k true))
    (hf : GTME W sX E (k false)) :
    GTME W sX E ((liftM (IsInHost ()) : SailME Unit Bool) >>= k) := by
  have hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GTME W sX E (k b) := by
    intro b hb; cases b; exact hf; exact ht (hb rfl)
  intro s hs
  have hrun := SimdAccess.isInHost_run s hs.1.1.1.1.user.el0
    hs.1.1.1.1.user.noAArch32Above hs.1.1.1.1.user.aa64el0
  have hmt := bumpsState_mt (SimdAccess.hostSites s.regs) s
  have htI : ExecInvW W sX (BtiStep.bumpsState (SimdAccess.hostSites s.regs) s) :=
    sI_same s _ (BtiStep.bumpsState_regs _ _) hmt.1 hmt.2 hs
  have hImpl : SimdAccess.hostAt s.regs = true → SimdAccess.el2At sX.regs = true := by
    intro hb
    rw [← el2At_of_execInvW hs]
    unfold SimdAccess.hostAt at hb
    simp only [Bool.and_eq_true] at hb
    exact hb.1.2
  have hEq : SailME.run ((liftM (IsInHost ()) : SailME Unit Bool) >>= k) s =
      SailME.run (k (SimdAccess.hostAt s.regs))
        (BtiStep.bumpsState (SimdAccess.hostSites s.regs) s) := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
  rw [hEq]; exact hk (SimdAccess.hostAt s.regs) hImpl _ htI

theorem ps_haveFGTExt {W : Footprint} {sX : State} : Ps W sX (HaveFGTExt ()) := by
  unfold HaveFGTExt; exact ps_isFeatureImplemented .FEAT_FGT

theorem ps_haveIDSExt {W : Footprint} {sX : State} : Ps W sX (HaveIDSExt ()) := by
  unfold HaveIDSExt; exact ps_isFeatureImplemented .FEAT_IDST

theorem ps_haveFeatTIDCP1 {W : Footprint} {sX : State} : Ps W sX (HaveFeatTIDCP1 ()) := by
  unfold HaveFeatTIDCP1; exact ps_isFeatureImplemented .FEAT_TIDCP1

private theorem elK_mt (el : BitVec 2) (sec : Bool) (s : State) :
    (IsaWitness.Std.Regime.elK el sec s).2.mem = s.mem ∧
      (IsaWitness.Std.Regime.elK el sec s).2.tags = s.tags := by
  unfold IsaWitness.Std.Regime.elK
  simp only [bumpState]
  repeat (first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ | split)

private theorem isSecureBelowEL3_mt (s : State) :
    (IsaWitness.Std.Regime.isSecureBelowEL3 s).2.mem = s.mem ∧
      (IsaWitness.Std.Regime.isSecureBelowEL3 s).2.tags = s.tags := by
  unfold IsaWitness.Std.Regime.isSecureBelowEL3; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem ps_elUsingAArch32 {W : Footprint} {sX : State} (el : BitVec 2) (hne : el ≠ EL0) :
    Ps W sX (ELUsingAArch32 el) := by
  intro s _
  have hrun := IsaWitness.Std.Regime.elUsing_run el s hne
  have hregs := IsaWitness.Std.Regime.elUsing_regs el s
  have h1 := elK_mt el (IsaWitness.Std.Regime.isSecureBelowEL3 s).1
    (bumpState 488 (bumpState 487 (IsaWitness.Std.Regime.isSecureBelowEL3 s).2))
  have h2 := isSecureBelowEL3_mt s
  refine ⟨_, _, hrun, hregs, ?_, ?_⟩
  · unfold IsaWitness.Std.Regime.elUsing; exact h1.1.trans h2.1
  · unfold IsaWitness.Std.Regime.elUsing; exact h1.2.trans h2.2

theorem ps_impdef_rcs {W : Footprint} {sX : State} :
    Ps W sX (__IMPDEF_boolean "Reserved Control Space EL0 Trapped") := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  first | with_reducible exact ps_readReg _ | with_reducible exact ps_pure _

open Lean Meta Elab Tactic in
elab "proj_guard_head_have" : tactic => do
  let tgt ← getMainTarget
  if tgt.getAppNumArgs == 0 then throwError "no args"
  let m := tgt.getAppArgs.back!
  unless m.isAppOf ``letFun do throwError "not letFun"

open Lean Meta Elab Tactic in
elab "proj_guard_bind_have" : tactic => do
  let tgt ← getMainTarget
  if tgt.getAppNumArgs == 0 then throwError "no args"
  let m := tgt.getAppArgs.back!
  unless m.isAppOf ``Bind.bind && m.getAppNumArgs ≥ 6 do throwError "not bind"
  let lhs := m.getAppArgs[4]!
  unless lhs.isAppOf ``letFun do throwError "lhs not letFun"

open Lean Meta Elab Tactic in
elab "proj_guard_trap" : tactic => do
  let tgt ← getMainTarget
  if tgt.getAppNumArgs == 0 then throwError "no args"
  let m := tgt.getAppArgs.back!
  let lhs := if m.isAppOf ``Bind.bind && m.getAppNumArgs ≥ 6 then m.getAppArgs[4]! else m
  unless lhs.isAppOf ``liftM && lhs.getAppNumArgs ≥ 1 do throwError "not liftM"
  unless lhs.getAppArgs.back!.isAppOf ``ArmFull.Functions.AArch64_SystemAccessTrap do
    throwError "not trap"

/-- `AArch64_UnallocatedSysRegAccess` outside the IMPDEF space is terminal-safe at EL0. -/
theorem unalloc_sysReg_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (read : Bool) (t : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) &&
             (crn == 0b1011#4 || crn == 0b1111#4)) = false) :
    GT W sX E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) := by
  unfold AArch64_UnallocatedSysRegAccess
  change GTME W sX E _
  have hec24 : (↑(BitVec.toNat 0x18#8) : Int) = 0 ∨ (↑(BitVec.toNat 0x18#8) : Int) = 7 ∨
      (↑(BitVec.toNat 0x18#8) : Int) = 24 ∨ (↑(BitVec.toNat 0x18#8) : Int) = 25 ∨
      (↑(BitVec.toNat 0x18#8) : Int) = 29 := by decide
  have hecIte : ∀ b : Bool,
      (if b = true then (↑(BitVec.toNat 0x18#8) : Int) else (↑(BitVec.toNat 0x0#4) : Int)) = 0 ∨
      (if b = true then (↑(BitVec.toNat 0x18#8) : Int) else (↑(BitVec.toNat 0x0#4) : Int)) = 7 ∨
      (if b = true then (↑(BitVec.toNat 0x18#8) : Int) else (↑(BitVec.toNat 0x0#4) : Int)) = 24 ∨
      (if b = true then (↑(BitVec.toNat 0x18#8) : Int) else (↑(BitVec.toNat 0x0#4) : Int)) = 25 ∨
      (if b = true then (↑(BitVec.toNat 0x18#8) : Int) else (↑(BitVec.toNat 0x0#4) : Int)) = 29 :=
        by
    intro b; cases b <;> decide
  have hel1 : (EL0 == EL1) = false := by decide
  have hel2 : (EL0 == EL2) = false := by decide
  have hel3 : (EL0 == EL3) = false := by decide
  have hslice : ((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2) == 0b01#2 ||
      Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2) == 0b11#2) &&
      (Sail.BitVec.castWidth (m := 4) (BitVec.slice crn 0 4) == 0b1011#4 ||
      Sail.BitVec.castWidth (m := 4) (BitVec.slice crn 0 4) == 0b1111#4)) = false := by
    simpa [BitVec.slice, Sail.BitVec.castWidth] using himp
  -- Replay the successful branches of the head-only search in depth-first order.
  replay_first #[
    16, 29, 30, 16, 23, 16, 17, 16, 17, 41, 16, 17, 41, 17, 41, 17, 16, 23, 16, 17, 41, 16,
    16, 23, 16, 17, 41, 16, 23, 17, 17, 42, 32, 42, 16, 23, 16, 16, 25, 16, 16, 34, 17, 41,
    16, 36, 17, 41, 13, 11, 17, 41, 11, 41, 16, 17, 41, 17, 41, 11, 16, 33, 41, 16, 16, 23,
    17, 17, 42, 16, 16, 26, 16, 17, 41, 17, 41, 16, 16, 26, 16, 36, 17, 41, 12, 17, 16, 23,
    16, 17, 41, 16, 17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16, 35, 16, 16, 23, 16,
    17, 17, 41, 12, 17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 17, 41, 16,
    17, 16, 17, 17, 42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42,
    0, 41, 17, 41, 17, 16, 23, 16, 17, 41, 16, 17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17,
    42, 16, 35, 16, 16, 23, 16, 17, 17, 41, 12, 17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17,
    42, 42, 0, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41,
    16, 17, 16, 17, 17, 42, 42, 0, 16, 17, 41, 16, 36, 17, 41, 16, 16, 16, 25, 16, 36, 17,
    41, 12, 10, 41, 17, 41, 10, 16, 16, 26, 16, 36, 17, 41, 12, 17, 16, 23, 16, 17, 41, 16,
    17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16, 35, 16, 16, 23, 16, 17, 17, 41, 12,
    17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 17, 41, 16, 17, 16, 17, 17,
    42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 41, 17, 41,
    17, 16, 23, 16, 17, 41, 16, 17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16, 35, 16,
    16, 23, 16, 17, 17, 41, 12, 17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16,
    17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17, 16, 17,
    17, 42, 42, 0, 17, 41, 16, 16, 26, 16, 36, 17, 41, 12, 17, 16, 23, 16, 17, 41, 16, 17,
    41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16, 35, 16, 16, 23, 16, 17, 17, 41, 12, 17,
    42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 17, 41, 16, 17, 16, 17, 17, 42,
    42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 41, 17, 41, 17,
    16, 23, 16, 17, 41, 16, 17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16, 35, 16, 16,
    23, 16, 17, 17, 41, 12, 17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 17,
    41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17, 16, 17, 17,
    42, 42, 0, 16, 23, 16, 17, 41, 16, 17, 41, 16, 25, 16, 16, 36, 17, 16, 17, 17, 42, 16,
    35, 16, 16, 23, 16, 17, 17, 41, 12, 17, 42, 0, 42, 0, 41, 16, 17, 16, 17, 17, 42, 42,
    0, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 16, 23, 17, 41, 16, 17, 41, 16, 17,
    16, 17, 17, 42, 42, 0, 16, 17, 17, 42, 16, 23, 16, 17, 41, 16, 17, 41, 16, 25, 16, 16,
    36, 17, 16, 17, 17, 42, 16, 35, 16, 16, 23, 16, 17, 17, 41, 12, 17, 42, 0, 42, 0, 41,
    16, 17, 16, 17, 17, 42, 42, 0, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0, 16, 16, 23,
    17, 41, 16, 17, 41, 16, 17, 16, 17, 17, 42, 42, 0] [
    with_reducible exact gtme_throw_undef,
    with_reducible exact gtme_pure,
    with_reducible exact psOrGTME_pure,
    with_reducible exact psOrGTME_throw_undef,
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL1 _ (Or.inl rfl) hec24)),
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL1 _ (Or.inl rfl) (hecIte _))),
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL2 _ (Or.inr (Or.inl ⟨rfl, by
      assumption⟩)) hec24)),
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL2 _ (Or.inr (Or.inl ⟨rfl, by
      assumption⟩)) (hecIte _))),
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL3 _ (Or.inr (Or.inr rfl))
      hec24)),
    (proj_guard_trap; with_reducible exact (psOrGTME_trap hTrap EL3 _ (Or.inr (Or.inr rfl))
      (hecIte
      _))),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL1 _ (Or.inl rfl) hec24)),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL1 _ (Or.inl rfl) (hecIte _))),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL2 _ (Or.inr (Or.inl ⟨rfl, by
      assumption⟩)) hec24)),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL2 _ (Or.inr (Or.inl ⟨rfl, by
      assumption⟩)) (hecIte _))),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL3 _ (Or.inr (Or.inr rfl))
      hec24)),
    (proj_guard_trap; with_reducible apply (gtme_bind_trap hTrap EL3 _ (Or.inr (Or.inr rfl))
      (hecIte
      _))),
    (with_reducible apply gtme_bind_assoc),
    (with_reducible apply gtme_bind_pure),
    (proj_guard_bind_have; with_reducible apply gtme_bind_have),
    (with_reducible apply psOrGTME_bind_assoc),
    (with_reducible apply psOrGTME_bind_pure),
    (proj_guard_bind_have; with_reducible apply psOrGTME_bind_have),
    (proj_guard_head_have; with_reducible apply psOrGTME_have),
    ((with_reducible apply gtme_bind_readPSTATE); intro _ hEL;
        simp only [hEL, hel1, hel2, hel3,
          Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.and_true]),
    ((with_reducible apply psOrGTME_bind_readPSTATE); intro _ hEL;
        simp only [hEL, hel1, hel2, hel3,
          Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.and_true]),
    ((with_reducible apply gtme_bind_el2Enabled); (intro _; try simp only [Bool.true_eq_true,
      Bool.not_true, ↓reduceIte]); try simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]),
    ((with_reducible apply gtme_bind_isInHost); (intro _; try simp only [Bool.true_eq_true,
      Bool.not_true, ↓reduceIte]); try simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]),
    ((with_reducible apply psOrGTME_bind_el2Enabled); (intro _; try simp only [Bool.true_eq_true,
      Bool.not_true, ↓reduceIte]); try simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]),
    ((with_reducible apply psOrGTME_bind_isInHost); (intro _; try simp only [Bool.true_eq_true,
      Bool.not_true, ↓reduceIte]); try simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]),
    (with_reducible refine gtme_bind_ps (psME_lift (ps_occLabel _)) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift (ps_undef_bool _)) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift ps_haveFGTExt) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift ps_haveIDSExt) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift ps_haveFeatTIDCP1) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift (ps_elUsingAArch32 EL2 (by decide))) fun _ =>
      ?_),
    (with_reducible refine gtme_bind_ps (psME_lift ps_impdef_rcs) fun _ => ?_),
    (with_reducible refine gtme_bind_ps (psME_lift (ps_readReg _)) fun _ => ?_),
    (with_reducible refine psOrGTME_bind_ps (psME_lift (ps_elUsingAArch32 EL2 (by decide))) fun _
      => ?_),
    (with_reducible refine psOrGTME_bind_ps (psME_lift ps_impdef_rcs) fun _ => ?_),
    (with_reducible refine psOrGTME_bind_ps (psME_lift (ps_readReg _)) fun _ => ?_),
    (proj_guard_head_have; (with_reducible apply gtme_have_seq); intro _),
    (with_reducible apply gtme_bind_ite <;>
        (intro hc; try (simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, Bool.not_true, hslice] at hc; done); try simp only [Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hslice])),
    (with_reducible apply gtme_ite_h <;>
        (intro hc; try (simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, Bool.not_true, hslice] at hc; done); try simp only [Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hslice])),
    (with_reducible apply psOrGTME_bind_ite <;>
        (intro hc; try (simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, Bool.not_true, hslice] at hc; done); try simp only [Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hslice])),
    (with_reducible apply psOrGTME_ite_h <;>
        (intro hc; try (simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, Bool.not_true, hslice] at hc; done); try simp only [Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hslice])),
    (simp only [Bool.false_eq_true, ↓reduceIte, hslice])]

end IsaWitness.ModelIface.Step.SysReg.Projected
