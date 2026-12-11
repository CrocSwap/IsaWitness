/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Arch.Translate.Internal.Run

/-!
# S3: the ESB hint (error synchronization barrier) at EL0
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

variable {W : Footprint} {sX : IsaWitness.Std.State}

private theorem bumps_frame (ks : List Nat) (s : IsaWitness.Std.State) : Frame s (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => exact Frame.refl s
  | cons k ks ih => exact (frame_bump k s).trans (ih (bumpState k s))

private theorem execInvW_frame {s t : IsaWitness.Std.State} (h : Frame s t) (hs : ExecInvW W sX s) : ExecInvW W sX t :=
  execInvW_same h.1 h.2.1 h.2.2.2.2.2.2 hs

/-! ## Queries at an EL0 strong state -/

/-- A register query: returns `f regs`, moving only occurrence counters. -/
private def RQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (f : Regs → α) (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t, m s = .ok (f s.regs) t ∧ Frame s t

/-- A query with an unconstrained value (oracle draws), moving only occurrence counters. -/
private def DQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧ Frame s t

/-- A query run from states whose registers satisfy `P`, with result postcondition `Q`. -/
private def PQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (P : Regs → Prop) (Q : Regs → α → Prop)
    (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → ∃ v t, m s = .ok v t ∧ Frame s t ∧ Q s.regs v

private theorem rq_pure {α : Type} (x : α) : RQ W sX (fun _ => x) (pure x : SailM α) :=
  fun s _ => ⟨s, rfl, Frame.refl s⟩

private theorem rq_readReg {α : Type} (R : RegisterRef Regs α) : RQ W sX (fun r => R.get r) (readReg R : SailM α) :=
  fun s _ => ⟨s, PreSail.readReg_apply R s, Frame.refl s⟩

private theorem rq_el2 : RQ W sX (fun r => SimdAccess.el2At r) (EL2Enabled ()) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  exact ⟨_, by rw [Regime.el2Enabled_run s, SimdAccess.el2EnabledSites s hU.noAArch32Above hU.aa64el0],
    bumps_frame _ _⟩

private theorem rq_feat (f : Feature) : RQ W sX (fun r => featureAt r f) (IsFeatureImplemented f) :=
  fun s _ => ⟨s, Exception.isFeatureImplemented_run f s, Frame.refl s⟩

private theorem rq_haveEL (el : BitVec 2) : RQ W sX (fun r => Regime.haveEL r el) (HaveEL el) :=
  fun s _ => ⟨s, Regime.haveEL_run el s, Frame.refl s⟩

private theorem rq_halted : RQ W sX (fun r => haltedAt r) (Halted ()) :=
  fun s _ => ⟨s, halted_run s, Frame.refl s⟩

private theorem rq_edscr : RQ W sX (fun r => Exception.edscrB r) (EDSCR_read ()) :=
  fun s _ => ⟨s, Exception.edscr_read_run s, Frame.refl s⟩

private theorem rq_isInHost : RQ W sX (fun r => SimdAccess.hostAt r) (IsInHost ()) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  exact ⟨_, SimdAccess.isInHost_run s hU.el0 hU.noAArch32Above hU.aa64el0, bumps_frame _ _⟩

private theorem rq_bind {α β : Type} {f : Regs → α} {g : α → Regs → β} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, RQ W sX (g v) (k v)) : RQ W sX (fun r => g (f r) r) (m >>= k) := fun s hs => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  obtain ⟨t2, hrun2, hf2⟩ := hk (f s.regs) t (execInvW_frame hf hs)
  refine ⟨t2, ?_, hf.trans hf2⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hf.1]

private theorem rq_ite {α : Type} (c : Bool) {f1 f2 : Regs → α} {a b : SailM α}
    (h1 : RQ W sX f1 a) (h2 : RQ W sX f2 b) :
    RQ W sX (fun r => if c then f1 r else f2 r) (if c then a else b) := by
  cases c
  · exact h2
  · exact h1

private theorem rq_bindD {α β : Type} {f : Regs → β} {m : SailM α} {k : α → SailM β}
    (hm : ∀ s, ∃ v t, m s = .ok v t ∧ Frame s t) (hk : ∀ v, RQ W sX f (k v)) : RQ W sX f (m >>= k) :=
  fun s hs => by
    obtain ⟨v, t, hrun, hf⟩ := hm s
    obtain ⟨t2, hrun2, hf2⟩ := hk v t (execInvW_frame hf hs)
    exact ⟨t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hf.1], hf.trans hf2⟩

private theorem drawBool_ok (n : Nat) : ∀ s, ∃ v t,
    (do let l ← PreSail.occLabel n; undefined_bool_at l () : SailM Bool) s = .ok v t ∧ Frame s t :=
  fun s => ⟨_, _, rfl, frame_bump n s⟩

private theorem drawBv_ok (n w : Nat) : ∀ s, ∃ v t,
    (do let l ← PreSail.occLabel n; undefined_bitvector_at l w : SailM (BitVec w)) s = .ok v t ∧ Frame s t :=
  fun s => ⟨_, _, rfl, frame_bump n s⟩

private theorem dq_of_rq {α : Type} {f : Regs → α} {m : SailM α} (h : RQ W sX f m) : DQ W sX m :=
  fun s hs => let ⟨t, h1, h2⟩ := h s hs; ⟨_, t, h1, h2⟩

private theorem dq_occ (n : Nat) : DQ W sX (PreSail.occLabel n : SailM ChoiceLabel) :=
  fun s _ => ⟨_, _, rfl, frame_bump n s⟩

private theorem dq_undefBool (l : ChoiceLabel) : DQ W sX (undefined_bool_at l () : SailM Bool) :=
  fun s _ => ⟨_, s, rfl, Frame.refl s⟩

private theorem dq_undefBv (l : ChoiceLabel) (n : Nat) : DQ W sX (undefined_bitvector_at l n : SailM (BitVec n)) :=
  fun s _ => ⟨_, s, rfl, Frame.refl s⟩

private theorem dq_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : DQ W sX a) (h2 : DQ W sX b) : DQ W sX (if c then a else b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

private theorem dq_map {α β : Type} (g : α → β) {m : SailM α} (hm : DQ W sX m) : DQ W sX (g <$> m) :=
  fun s hs => by
    obtain ⟨v, t, hrun, hf⟩ := hm s hs
    exact ⟨g v, t, by simp only [Functor.map, EStateM.map, hrun], hf⟩

private theorem dq_secureOnly : DQ W sX (SecureOnlyImplementation ()) := fun s _ =>
  ⟨_, s, by unfold SecureOnlyImplementation __IMPDEF_boolean; exact Regime.secureOnly_run s, Frame.refl s⟩

private theorem dq_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : DQ W sX m) (hk : ∀ v, DQ W sX (k v)) : DQ W sX (m >>= k) := fun s hs => by
  obtain ⟨v, t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2⟩ := hk v t (execInvW_frame hf hs)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2], hf.trans hf2⟩

private theorem pq_bind {α β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} {f : Regs → α} {m : SailM α}
    {k : α → SailM β} (hm : RQ W sX f m) (hk : ∀ v, PQ W sX (fun r => P r ∧ f r = v) Q (k v)) :
    PQ W sX P Q (m >>= k) := fun s hs hP => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2, hQ⟩ := hk (f s.regs) t (execInvW_frame hf hs) ⟨hf.1 ▸ hP, by rw [hf.1]⟩
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2], hf.trans hf2, hf.1 ▸ hQ⟩

private theorem pq_bindD {α β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} {m : SailM α}
    {k : α → SailM β} (hm : DQ W sX m) (hk : ∀ v, PQ W sX P Q (k v)) : PQ W sX P Q (m >>= k) := fun s hs hP => by
  obtain ⟨v, t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2, hQ⟩ := hk v t (execInvW_frame hf hs) (hf.1 ▸ hP)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2], hf.trans hf2, hf.1 ▸ hQ⟩

private theorem pq_ite {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → PQ W sX P Q a) (h2 : c = false → PQ W sX P Q b) : PQ W sX P Q (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem pq_bind_ite {α β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} (c : Bool) {a b : SailM α}
    {k : α → SailM β} (h1 : c = true → PQ W sX P Q (a >>= k)) (h2 : c = false → PQ W sX P Q (b >>= k)) :
    PQ W sX P Q ((if c then a else b) >>= k) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem pq_bind_assoc {α γ β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} {m : SailM α}
    {f : α → SailM γ} {k : γ → SailM β} (h : PQ W sX P Q (m >>= fun x => f x >>= k)) :
    PQ W sX P Q ((m >>= f) >>= k) := by
  rw [bind_assoc]; exact h

private theorem pq_pure {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} (x : α) (h : ∀ r, P r → Q r x) :
    PQ W sX P Q (pure x : SailM α) := fun s _ hP => ⟨x, s, rfl, Frame.refl s, h _ hP⟩

private theorem pq_absurd {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : PQ W sX P Q m :=
  fun s hs hP => (h s hs hP).elim

private theorem host_el2 (r : Regs) : SimdAccess.hostAt r = true → SimdAccess.el2At r = true := by
  simp only [SimdAccess.hostAt, Bool.and_eq_true]; exact fun h => h.1.2

private theorem el0_of_execInvW {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) : s.regs.PSTATE.EL = EL0 :=
  ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0

macro "rq_solve" : tactic => `(tactic| repeat' (first
  | exact rq_pure _ | exact rq_readReg _ | exact rq_el2 | exact rq_feat _ | exact rq_haveEL _
  | exact rq_halted | exact rq_edscr | exact rq_isInHost
  | (apply rq_bindD (drawBool_ok _)) | (apply rq_bindD (drawBv_ok _ _))
  | apply rq_bind | apply rq_ite | intro _))

macro "dq_solve" : tactic => `(tactic| repeat' (first
  | exact dq_occ _ | exact dq_undefBool _ | exact dq_undefBv _ _ | exact dq_secureOnly
  | (apply dq_of_rq; rq_solve; done)
  | apply dq_bind | apply dq_map | apply dq_ite | intro _))

macro "pq_step" : tactic => `(tactic| (first
  | (apply pq_pure; intro r hP h; exact absurd h (by decide))
  | (apply pq_pure; intro r hP _ h; exact absurd h (by decide))
  | (apply pq_pure; intro r hP
     cases hel : SimdAccess.el2At r
     · have hh : SimdAccess.hostAt r = false := by simp [SimdAccess.hostAt, hel]
       cases hA : (Register.PSTATE.get r).A == 1#1 <;> simp_all [EL0, EL1, EL2, EL3]
     · cases hh : SimdAccess.hostAt r <;> cases hA : (Register.PSTATE.get r).A == 1#1 <;>
         simp_all [EL0, EL1, EL2, EL3]
     done)
  | (apply pq_bind; (case hm => rq_solve; done))
  | (apply pq_bindD; (case hm => dq_solve; done))
  | apply pq_ite
  | intro _
  | (apply pq_absurd; intro s hs hP; have := el0_of_execInvW hs; simp_all [Register.PSTATE]; done)))

macro "pq_stepI" : tactic => `(tactic| (first
  | (apply pq_bind; (case hm => rq_solve; done))
  | (apply pq_bindD; (case hm => (first
      | exact dq_occ _
      | (apply dq_bind; exact dq_occ _; intro _; first | exact dq_undefBool _ | exact dq_undefBv _ _)); done))
  | apply pq_bind_ite
  | apply pq_bind_assoc
  | pq_step))


private theorem bind_ok_sailME' {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    {s s' : IsaWitness.Std.State} {a : α} (hx : (x : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s') :
    ((x >>= k : SailME ε β) : SailM (Except (Error exception ⊕ ε) β)) s = k a s' := by
  show EStateM.bind x (ExceptT.bindCont k) s = k a s'
  simp only [EStateM.bind, hx, ExceptT.bindCont]

private theorem lift_ok_sailME' {ε α : Type} {x : SailM α} {s s' : IsaWitness.Std.State} {a : α}
    (hx : x s = .ok a s') : ((liftM x : SailME ε α) : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s' := by
  show EStateM.bind x (fun v => pure (Except.ok v)) s = .ok (.ok a) s'
  simp only [EStateM.bind, hx, pure, EStateM.pure]

private theorem run_sailME_frame {α : Type} {m : SailME α α} {s : IsaWitness.Std.State}
    (h : ∃ v t, (m : SailM (Except (Error exception ⊕ α) α)) s = .ok (Except.ok v) t ∧ Frame s t) :
    ∃ v t, SailME.run m s = .ok v t ∧ Frame s t := by
  obtain ⟨v, t, hok, hf⟩ := h
  refine ⟨v, t, ?_, hf⟩
  unfold SailME.run PreSail.PreSailME.run
  exact Regime.bind_okS hok

/-- `SecurityStateAtEL el` at an EL0 state without RME, for any `el` other than a disabled EL2. -/
private theorem secState_ok (el : BitVec 2) (s : IsaWitness.Std.State)
    (hrme : featureAt s.regs .FEAT_RME = false) (h32 : Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (hel2 : el = EL2 → SimdAccess.el2At s.regs = true) :
    ∃ v t, SecurityStateAtEL el s = .ok v t ∧ Frame s t := by
  let s1 := bumpState 503 s
  have hr1 : s1.regs = s.regs := rfl
  have hrme1 : HaveRME () s1 = .ok false s1 := by
    unfold HaveRME; rw [IsaWitness.Std.feature_run, hr1, hrme]
  have hel3 : HaveEL EL3 s1 = .ok (Regime.haveEL s.regs EL3) s1 := by
    rw [Regime.haveEL_run, hr1]
  have hsec : SecureOnlyImplementation () s1 = .ok true s1 := by
    unfold SecureOnlyImplementation __IMPDEF_boolean; exact Regime.secureOnly_run s1
  have ha32 : ELUsingAArch32 EL3 s1 = .ok (Regime.elUsing EL3 s1).1 (Regime.elUsing EL3 s1).2 :=
    Regime.elUsing_run EL3 s1 Regime.el3_ne
  have hstep0 : ((do let l ← liftM (occLabel 503); liftM (undefined_bitvector_at l 2) :
      SailME SecurityState (BitVec 2)) : SailM _) s =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) (ChoiceLabel.occ 503 (s.choiceOcc.getD 503 0))
        s.choiceState)) s1 := rfl
  have hf1 : Frame s s1 := frame_bump 503 s
  unfold SecurityStateAtEL
  apply run_sailME_frame
  rw [bind_ok_sailME' hstep0, bind_ok_sailME' (lift_ok_sailME' hrme1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_sailME' (lift_ok_sailME' hel3)]
  cases Regime.haveEL s.regs EL3 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [bind_ok_sailME' (lift_ok_sailME' hsec)]
    exact ⟨_, _, rfl, hf1⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h3 : el == EL3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEl2 : ∃ t2, ((do if (el != EL2) = true then pure true else liftM (EL2Enabled ()) :
          SailME SecurityState Bool) : SailM _) s1 = .ok (.ok true) t2 ∧ Frame s1 t2 := by
        cases h2 : el != EL2
        · have he : el = EL2 := by simpa using h2
          have hen := hel2 he
          refine ⟨BtiStep.bumpsState (SimdAccess.el2Sites s1.regs) s1, ?_, bumps_frame _ _⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact lift_ok_sailME' (by
            rw [Regime.el2Enabled_run s1, SimdAccess.el2EnabledSites s1 (hr1 ▸ h32) (hr1 ▸ h64), hr1, hen])
        · exact ⟨s1, rfl, Frame.refl _⟩
      obtain ⟨t2, ht2, hf2⟩ := hEl2
      rw [bind_ok_sailME' ht2]
      rw [bind_ok_sailME' (lift_ok_sailME' (show ArmFull.assert true "sail-inputs/03-v8_base.sail:4136.39-4136.40" t2 =
        .ok () t2 from rfl))]
      have ha32' : ELUsingAArch32 EL3 t2 = .ok (Regime.elUsing EL3 t2).1 (Regime.elUsing EL3 t2).2 :=
        Regime.elUsing_run EL3 t2 Regime.el3_ne
      rw [bind_ok_sailME' (lift_ok_sailME' ha32')]
      have hfu := IsaWitness.Std.Translate.Proof.elUsing_frame EL3 t2
      cases (Regime.elUsing EL3 t2).1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [bind_ok_sailME' (lift_ok_sailME' (show (readReg Register.SCR_EL3 : SailM (BitVec 64)) _ = .ok _ _ from rfl))]
        exact ⟨_, _, rfl, hf1.trans (hf2.trans hfu)⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [bind_ok_sailME' (lift_ok_sailME' (show (readReg Register.SCR : SailM (BitVec 32)) _ = .ok _ _ from rfl))]
        exact ⟨_, _, rfl, hf1.trans (hf2.trans hfu)⟩
    · simp only [↓reduceIte]
      exact ⟨_, _, rfl, hf1⟩


private theorem dq_apply {α : Type} {m : SailM α} (h : DQ W sX m) {s0 s : IsaWitness.Std.State}
    (hs : ExecInvW W sX s) (hf : Frame s0 s) : ∃ v t, m s = .ok v t ∧ Frame s0 t := by
  obtain ⟨v, t, h1, h2⟩ := h s hs
  exact ⟨v, t, h1, hf.trans h2⟩

/-- `ExternalDebugInterruptsDisabled el` succeeds at an EL0 strong state without RME, unless `el` is a disabled EL2. -/
private theorem edid_ok (el : BitVec 2) (s : IsaWitness.Std.State) (hs : ExecInvW W sX s)
    (hrme : featureAt s.regs .FEAT_RME = false) (hel2 : el = EL2 → SimdAccess.el2At s.regs = true) :
    ∃ v t, ExternalDebugInterruptsDisabled el s = .ok v t ∧ Frame s t := by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  unfold ExternalDebugInterruptsDisabled
  obtain ⟨d, s1, h1, f1⟩ := drawBool_ok 1929 s
  rw [Regime.bind_okS h1]
  obtain ⟨ss, s2, h2, f2⟩ := secState_ok el s1 (f1.1 ▸ hrme) (f1.1 ▸ hU.noAArch32Above) (f1.1 ▸ hU.aa64el0)
    (f1.1 ▸ hel2)
  rw [Regime.bind_okS h2]
  refine dq_apply ?_ (execInvW_frame (f1.trans f2) hs) (f1.trans f2)
  cases ss <;> dq_solve

/-- An unmasked physical SError targets EL2 only when EL2 is enabled. -/
private theorem pq_target :
    PQ W sX (fun r => (Register.PSTATE.get r).EL = EL0) (fun r v => v.1 = false → v.2 = EL2 → SimdAccess.el2At r = true) (AArch64_PhysicalSErrorTarget ()) := by
  unfold AArch64_PhysicalSErrorTarget
  dsimp only
  iterate 300 (all_goals (try pq_step))
  all_goals try (
    rename_i s hs hP
    refine ⟨_, _, rfl, Frame.refl _, ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hP
    have hhe := host_el2 s.regs
    subst_vars
    cases hel : SimdAccess.el2At s.regs <;> cases hh : SimdAccess.hostAt s.regs <;>
      cases hA : (Register.PSTATE.get s.regs).A == 1#1 <;>
      cases hdf : featureAt s.regs .FEAT_DoubleFault2 <;> simp_all [EL0, EL1, EL2, EL3]; done)
  all_goals (
    rename_i s hs hP
    refine ⟨_, _, rfl, Frame.refl _, ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hP
    have hhe := host_el2 s.regs
    subst_vars
    cases hel : SimdAccess.el2At s.regs <;> cases hh : SimdAccess.hostAt s.regs <;>
      cases hA : (Register.PSTATE.get s.regs).A == 1#1 <;>
      cases hdf : featureAt s.regs .FEAT_DoubleFault2 <;> simp_all [EL0, EL1, EL2, EL3])

/-! ## Unmasked at `PSTATE.A = 0` -/

private theorem pq_and {α : Type} {P : Regs → Prop} {Q1 Q2 : Regs → α → Prop} {m : SailM α}
    (h1 : PQ W sX P Q1 m) (h2 : PQ W sX P Q2 m) : PQ W sX P (fun r v => Q1 r v ∧ Q2 r v) m := fun s hs hP => by
  obtain ⟨v, t, e, f, q1⟩ := h1 s hs hP
  obtain ⟨v', t', e', _, q2⟩ := h2 s hs hP
  rw [e] at e'
  cases e'
  exact ⟨v, t, e, f, q1, q2⟩

private theorem pq_mono {α : Type} {P P' : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    (hP : ∀ r, P' r → P r) (h : PQ W sX P Q m) : PQ W sX P' Q m := fun s hs hP' => h s hs (hP _ hP')

/-- At EL0 with `PSTATE.A = 0` the physical SError is unmasked. -/
private theorem pq_target_unmasked :
    PQ W sX (fun r => (Register.PSTATE.get r).EL = EL0 ∧ (Register.PSTATE.get r).A = 0#1)
      (fun _ v => v.1 = false ∧ v.2 ≠ EL0) (AArch64_PhysicalSErrorTarget ()) := by
  unfold AArch64_PhysicalSErrorTarget
  unfold IsSCTLR2EL1Enabled IsSCTLR2EL2Enabled EffectiveEA HaveDoubleFault2Ext HaveDoubleFaultExt IsHCRXEL2Enabled
  try unfold HaveFeatSCTLR2
  try unfold HaveFeatHCX
  try unfold HaveAArch64
  dsimp only
  iterate 300 (all_goals (try pq_stepI))
  all_goals (
    rename_i s hs hP
    refine ⟨_, _, rfl, Frame.refl _, ?_⟩
    repeat (obtain ⟨hP, _⟩ := hP)
    have hhe := host_el2 s.regs
    subst_vars
    cases hel : SimdAccess.el2At s.regs <;> cases hh : SimdAccess.hostAt s.regs <;>
      cases hdf : featureAt s.regs .FEAT_DoubleFault2 <;> simp_all [EL0, EL1, EL2, EL3])




private theorem pq_apply {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α} (h : PQ W sX P Q m)
    {s0 s : IsaWitness.Std.State} (hs : ExecInvW W sX s) (hP : P s.regs) (hf : Frame s0 s) :
    ∃ v t, m s = .ok v t ∧ Frame s0 t ∧ Q s0.regs v := by
  obtain ⟨v, t, h1, h2, h3⟩ := h s hs hP
  exact ⟨v, t, h1, hf.trans h2, hf.1 ▸ h3⟩

private theorem intdis0_lsb : Sail.BitVec.extractLsb (0#2 : BitVec 2) 1 1 = 0#1 := by decide
private theorem intdis0_join : BitVec.join1 [BitVec.access (0#2 : BitVec 2) 0] = 0#1 := by decide
private theorem intdis0_bit0 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#2 : BitVec 2) 0]) = 0#1 := by decide

/-- With `EDSCR.INTdis = 0b00`, external debug never disables interrupts targeting EL1, EL2 or EL3. -/
private theorem pq_edid (el : BitVec 2) (hel : el = EL1 ∨ el = EL2 ∨ el = EL3) :
    PQ W sX (fun r => _get_EDSCR_Type_INTdis (Exception.edscrB r) = 0#2 ∧ (el = EL2 → SimdAccess.el2At r = true))
      (fun _ v => v = false) (ExternalDebugInterruptsDisabled el) := by
  intro s hs hP
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have hrme : featureAt s.regs .FEAT_RME = false := ((cycleExecReady_iff s).1 hs.1.1.1).2.1
  unfold ExternalDebugInterruptsDisabled
  obtain ⟨d, s1, h1, f1⟩ := drawBool_ok 1929 s
  rw [Regime.bind_okS h1]
  obtain ⟨ss, s2, h2, f2⟩ := secState_ok el s1 (f1.1 ▸ hrme) (f1.1 ▸ hU.noAArch32Above) (f1.1 ▸ hU.aa64el0)
    (f1.1 ▸ hP.2)
  rw [Regime.bind_okS h2]
  refine pq_apply (P := fun r => _get_EDSCR_Type_INTdis (Exception.edscrB r) = 0#2) (Q := fun _ v => v = false) ?_
    (execInvW_frame (f1.trans f2) hs) ((f1.trans f2).1 ▸ hP.1) (f1.trans f2)
  unfold Havev8p4Debug
  rcases hel with rfl | rfl | rfl <;> simp (config := { decide := true }) only [EL1, EL2, EL3, ↓reduceIte] <;>
    iterate 60 (all_goals (try pq_step))
  all_goals (
    exfalso
    rename_i hA
    repeat (obtain ⟨hA, _⟩ := hA)
    subst_vars
    first
      | (simp_all [intdis0_lsb, intdis0_bit0, intdis0_join]; done)
      | (rename_i hx; rw [hA, intdis0_join] at hx; exact absurd hx (by decide)))

private theorem el_ne0_cases (t : BitVec 2) (h : t ≠ EL0) : t = EL1 ∨ t = EL2 ∨ t = EL3 := by
  revert t; decide

/-- At EL0 with `PSTATE.A = 0` and `EDSCR.INTdis = 0b00`, the ESB operation finds the physical SError unmasked
    and writes nothing. -/
private theorem esbOp_frame (s : IsaWitness.Std.State) (hs : ExecInvW W sX s)
    (hA : (Register.PSTATE.get s.regs).A = 0#1) (hInt : _get_EDSCR_Type_INTdis (Exception.edscrB s.regs) = 0#2) :
    ∃ t, AArch64_ESBOperation () s = .ok () t ∧ Frame s t := by
  have hEL : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs
  have hHalt : haltedAt s.regs = false := haltedAt_of_off ((cycleExecReady_iff s).1 hs.1.1.1).1.off
  unfold AArch64_ESBOperation
  obtain ⟨_, s1, h1, f1⟩ := drawBool_ok 1930 s
  rw [Regime.bind_okS h1]
  obtain ⟨_, s2, h2, f2⟩ := drawBv_ok 1931 2 s1
  rw [Regime.bind_okS h2]
  obtain ⟨_, s3, h3, f3⟩ := drawBool_ok 1932 s2
  rw [Regime.bind_okS h3]
  have f13 := f1.trans (f2.trans f3)
  have hs3 := execInvW_frame f13 hs
  obtain ⟨⟨m, tg⟩, s4, h4, f4, ⟨hm, hne⟩, hel2⟩ :=
    (pq_and pq_target_unmasked (pq_mono (fun _ h => h.1) pq_target)) s3 hs3 ⟨f13.1 ▸ hEL, f13.1 ▸ hA⟩
  dsimp only at hm hne hel2
  subst hm
  rw [Regime.bind_okS h4]
  have f14 := f13.trans f4
  have hs4 := execInvW_frame f14 hs
  simp only [bind_assoc]
  rw [Regime.bind_okS (halted_run s4), f14.1, hHalt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨d, s5, h5, f5, hd⟩ := pq_edid (W := W) (sX := sX) tg (el_ne0_cases tg hne) s4 hs4
    ⟨f14.1 ▸ hInt, fun h => f4.1 ▸ hel2 rfl h⟩
  subst hd
  rw [Regime.bind_okS h5]
  exact ⟨s5, rfl, f14.trans f5⟩


end

end IsaWitness.Std.Cycle.Proof
