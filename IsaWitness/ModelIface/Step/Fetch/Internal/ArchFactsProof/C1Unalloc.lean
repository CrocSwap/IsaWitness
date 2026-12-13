/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C1Handlers
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs

/-!
# C1: the unallocated feature-ID encodings trap at EL0

The 22 unallocated encodings of the feature-ID space go to `AArch64_UnallocatedSysRegAccess`, an
    early-return
(`SailME`) body. At EL0, for a read in the feature-ID space, with FEAT_IDST, it calls
`AArch64_SystemAccessTrap` with EC 0x18, to EL2 when EL2 is enabled, EL2 is not AArch32 and
    `HCR_EL2.TGE = 1`,
else to EL1. Without FEAT_AA32EL2, EL2 is never AArch32, so the target is `el0TrapTarget`.

`KeepsE` / `LeadE` are the `SailME` analogues of `Keeps` / `Lead`: a step that stays in the root's
    class, and a
run that ends in the error of an action satisfying `P`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C1

private theorem same_refl' (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl⟩

private theorem same_trans' {a b c : State} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private def NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s v t, m s ≠ .ok v t

private theorem noOk_bind_right {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := by
  intro s v t h
  change EStateM.bind x k s = .ok v t at h
  cases ox : x s with
  | ok a u => rw [EStateM.bind, ox] at h; exact hk a u v t h
  | error e u => rw [EStateM.bind, ox] at h; cases h

private theorem noOk_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → NoOk a) (hb : ¬ p → NoOk b) : NoOk (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h

private theorem noOk_endOfInstruction : NoOk (EndOfInstruction ()) := by
  intro s v t h
  simp [EndOfInstruction, sailThrow, PreSail.sailThrow, EStateM.throw] at h

private theorem takeExceptionInDebugState_noOk (el : BitVec 2) (rec : ExceptionRecord) :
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
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState;
       exact takeExceptionInDebugState_noOk _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-! ## Early-return analogues of `Keeps` and `Lead` -/

private def KeepsE {ε α : Type} (x : SailME ε α) (s : State) (v : α) : Prop :=
  ∃ t, ExceptT.run x s = .ok (.ok v) t ∧ Same s t

private def LeadE {ε α : Type} (X : SailME ε α) (s : State) (P : SailM Unit → Prop) : Prop :=
  ∃ (Y : SailM Unit) (s' : State) (e : Error exception) (f : State),
    P Y ∧ Same s s' ∧ Y s' = .error e f ∧ ExceptT.run X s = .error e f

private theorem run_bind_ok {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β} {u t : State}
    {v : α}
    (h : ExceptT.run x u = .ok (.ok v) t) : ExceptT.run (x >>= k) u = ExceptT.run (k v) t := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run] at h ⊢
  simp only [EStateM.bind, h]
  rfl

private theorem run_bind_err {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β} {u f : State}
    {e : Error exception} (h : ExceptT.run x u = .error e f) : ExceptT.run
        (x >>= k) u = .error e f := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run] at h ⊢
  simp only [EStateM.bind, h]

private theorem lE_bindL {ε α β : Type} {u : State} {x : SailME ε α} {k : α → SailME ε β}
    {P : SailM Unit → Prop}
    (h : LeadE x u P) : LeadE (x >>= k) u P := by
  obtain ⟨Y, s', e, f, hp, e1, hy, hx⟩ := h
  exact ⟨Y, s', e, f, hp, e1, hy, run_bind_err hx⟩

private theorem kE_r {ε α β : Type} {r u : State} {x : SailME ε α} {k : α → SailME ε β} {v : α}
    {w : β}
    (hr : Same r u) (hx : ∀ t, Same r t → KeepsE x t v) (hk : ∀ t, Same r t → KeepsE (k v) t w) :
    KeepsE (x >>= k) u w := by
  obtain ⟨t, h1, e1⟩ := hx u hr
  obtain ⟨t', h2, e2⟩ := hk t (same_trans' hr e1)
  refine ⟨t', ?_, same_trans' e1 e2⟩
  rw [run_bind_ok h1]
  exact h2

private theorem lE_r {ε α β : Type} {r u : State} {x : SailME ε α} {k : α → SailME ε β} {v : α}
    {P : SailM Unit → Prop}
    (hr : Same r u) (hx : ∀ t, Same r t → KeepsE x t v) (hk : ∀ t, Same r t → LeadE (k v) t P) :
    LeadE (x >>= k) u P := by
  obtain ⟨t, h1, e1⟩ := hx u hr
  obtain ⟨Y, s', e, f, hp, e2, hy, h2⟩ := hk t (same_trans' hr e1)
  refine ⟨Y, s', e, f, hp, same_trans' e1 e2, hy, ?_⟩
  rw [run_bind_ok h1]
  exact h2

private theorem lE_ex {ε α β : Type} {r u : State} {x : SailME ε α} {k : α → SailME ε β}
    {P : SailM Unit → Prop}
    (hr : Same r u) (hx : ∃ v, KeepsE x u v) (hk : ∀ v t, Same r t → LeadE (k v) t P) :
    LeadE (x >>= k) u P := by
  obtain ⟨v, t, h1, e1⟩ := hx
  obtain ⟨Y, s', e, f, hp, e2, hy, h2⟩ := hk v t (same_trans' hr e1)
  refine ⟨Y, s', e, f, hp, same_trans' e1 e2, hy, ?_⟩
  rw [run_bind_ok h1]
  exact h2

private theorem kE_liftEx {ε α : Type} {u : State} {m : SailM α} (h : ∃ v, Keeps m u v) :
    ∃ v, KeepsE (liftM m : SailME ε α) u v := by
  obtain ⟨v, t', h1, g⟩ := h
  refine ⟨v, t', ?_, g⟩
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
             Functor.map,
    EStateM.map, h1]

private theorem occ_keeps' (n : Nat) (t : State) : ∃ l, Keeps (PreSail.occLabel n) t l :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem undefBool_keeps (l : ChoiceLabel) (t : State) : ∃ v, Keeps (undefined_bool_at l ())
    t v :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem kE_pure {ε α : Type} (v : α) (t : State) : KeepsE (pure v : SailME ε α) t v :=
  ⟨t, rfl, same_refl' t⟩

private theorem kE_lift {ε α : Type} {r : State} {m : SailM α} {v : α} (h : RQ r m v) :
    ∀ t, Same r t → KeepsE (liftM m : SailME ε α) t v := by
  intro t e
  obtain ⟨t', h1, g⟩ := h t e
  refine ⟨t', ?_, g⟩
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
             Functor.map,
    EStateM.map, h1]

private theorem lE_lift {ε : Type} {s : State} {m : SailM Unit} {P : SailM Unit → Prop}
    (h : Lead m s P)
    (herr : ∀ Y t, P Y → ∃ e f, Y t = .error e f) : LeadE (liftM m : SailME ε Unit) s P := by
  obtain ⟨Y, s', hp, e1, hy⟩ := h
  obtain ⟨e, f, he⟩ := herr Y s' hp
  refine ⟨Y, s', e, f, hp, e1, he, ?_⟩
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
             Functor.map,
    EStateM.map, hy, he]

private theorem lead_of_leadE {s : State} {X : SailME Unit Unit} {P : SailM Unit → Prop}
    (h : LeadE X s P) :
    Lead (SailME.run X) s P := by
  obtain ⟨Y, s', e, f, hp, e1, hy, hx⟩ := h
  refine ⟨Y, s', hp, e1, ?_⟩
  rw [hy]
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, Bind.bind, EStateM.bind, hx]

/-! ## Regime facts at EL0 -/

/-- Without FEAT_AA32EL2, EL2 is not AArch32 (and the query only moves the draw counters). -/
private theorem rq_elUsing2 (s : State) (h : featureAt s.regs .FEAT_AA32EL2 = false) :
    RQ s (ELUsingAArch32 EL2) false := by
  intro t e
  have ht : featureAt t.regs .FEAT_AA32EL2 = false := by rw [e.1]; exact h
  have hv : (Regime.elUsing EL2 t).1 = false := by
    simp only [Regime.elUsing, Regime.elK, Regime.bump_regs, Regime.isSecureBelowEL3_regs]
    simp (config := { decide := true }) [Regime.haveAArch32EL, ht]
  have hst : Same t (Regime.elUsing EL2 t).2 := by
    have hq : (Regime.elUsing EL2 t).2 = bumpState 488 (bumpState 487 (Regime.isSecureBelowEL3 t).2)
        :=
      by
      simp only [Regime.elUsing, Regime.elK, Regime.bump_regs, Regime.isSecureBelowEL3_regs]
      simp (config := { decide := true }) [Regime.haveAArch32EL, ht]
    rw [hq]
    unfold Regime.isSecureBelowEL3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl
  exact ⟨(Regime.elUsing EL2 t).2, by rw [Regime.elUsing_run EL2 t Regime.el2_ne, hv], hst.1,
         hst.2.1,
    hst.2.2.1, hst.2.2.2⟩

/-! ## The unallocated access at EL0 -/

/-- Every early-return error is an exception entry: entries never return normally. -/
private theorem entry_err (tg : BitVec 2) (s : State) (Y : SailM Unit) (t : State)
    (hp : ∃ record : ExceptionRecord, record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      Y = AArch64_TakeException tg record s.regs._PC 0) :
    ∃ e f, Y t = .error e f := by
  obtain ⟨record, -, -, rfl⟩ := hp
  cases h : AArch64_TakeException tg record s.regs._PC 0 t with
  | ok v u => exact absurd h (takeException_noOk _ _ _ _ t v u)
  | error e f => exact ⟨e, f, rfl⟩

set_option hygiene false in
local macro "usimp" : tactic => `(tactic| (try simp (config := { decide := true }) only [
  ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false,
  Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, hel, hidst, hT, EL0, EL1, EL2, EL3, bne,
  Bool.not_true, Bool.not_false, IsaWitness.Std.pstate_get, beq_self_eq_true, Bool.and_self]))

set_option hygiene false in
local macro "ustep" : tactic => `(tactic| first
  | exact kE_pure _ _
  | (refine kE_r (by assumption) (kE_lift (rq_readReg s _)) fun _ _ => ?_)
  | (refine kE_r (by assumption) (kE_lift (rq_feature s _)) fun _ _ => ?_)
  | (refine kE_r (by assumption) (kE_lift hE2) fun _ _ => ?_)
  | (refine kE_r (by assumption) (kE_lift (rq_elUsing2 s haa)) fun _ _ => ?_)
  | (refine kE_r (by assumption) (fun _ _ => ?_) fun _ _ => ?_)
  | (refine lE_r (by assumption) (kE_lift (rq_readReg s _)) fun _ _ => ?_)
  | (refine lE_r (by assumption) (kE_lift (rq_feature s _)) fun _ _ => ?_)
  | (refine lE_r (by assumption) (kE_lift hE2) fun _ _ => ?_)
  | (refine lE_r (by assumption) (kE_lift (rq_elUsing2 s haa)) fun _ _ => ?_)
  | (refine lE_ex (by assumption) (kE_liftEx (occ_keeps' _ _)) fun _ _ _ => ?_)
  | (refine lE_ex (by assumption) (kE_liftEx (undefBool_keeps _ _)) fun _ _ _ => ?_)
  | (refine lE_r (by assumption) (fun _ _ => ?_) fun _ _ => ?_)
  | (refine lE_bindL (lE_lift (trap_at s _ (by assumption) _ _ _ (by first
      | rfl
      | decide) hel ?_ hhave)
       (fun Y t hp => entry_err _ s Y t hp)); unfold el0TrapTarget; simp only [hT]; decide)
  | (refine lE_lift (trap_at s _ (by assumption) _ _ _ (by first | rfl | decide) hel ?_ hhave)
       (fun Y t hp => entry_err _ s Y t hp); unfold el0TrapTarget; simp only [hT]; decide))


/-- The unallocated access, at EL0 for a read in the feature-ID space, traps to `el0TrapTarget`. -/
theorem unalloc_lead (s u : State) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (e2 : Bool)
    (hsu : Same s u) (hel : s.regs.PSTATE.EL = 0#2) (hidst : featureAt s.regs .FEAT_IDST = true)
    (haa : featureAt s.regs .FEAT_AA32EL2 = false) (hE2 : RQ s (EL2Enabled ()) e2)
    (hhave : Regime.haveEL s.regs (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) = true)
    (hb3 : crm.getLsbD 3 = false) :
    Lead (AArch64_UnallocatedSysRegAccess 3#2 0#3 0#4 op2 crm true t) u (fun next => ∃ record,
      record.exceptype = .Exception_SystemRegisterTrap ∧
      record.syndrome = issOf (Register.«__ThisInstr».get s.regs) ∧
      next = AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) record
          s.regs._PC 0) := by
  have hfs : ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb crm 3 3)) == (0#1 : BitVec 1))
      = true := by
    revert hb3; revert crm; decide
  obtain ⟨tge, hT⟩ : ∃ tge, _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = tge := ⟨_, rfl⟩
  unfold AArch64_UnallocatedSysRegAccess
  apply lead_of_leadE
  rcases (by decide : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1) tge with rfl | rfl <;> cases e2 <;>
    repeat (usimp; (try simp only [hfs]); ustep)

end IsaWitness.Std.ArchFacts.C1
