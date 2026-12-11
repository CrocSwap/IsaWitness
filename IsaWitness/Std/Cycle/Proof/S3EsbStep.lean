/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import Lean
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
# S3 ESB: query predicates (`RQ`/`DQ`/`PQ`/`PR`) and the `pq_run` stepper

Shared by `S3EsbTarget`, `S3EsbHint` and `S3EsbMain`. `pq_run` steps a fixed-register `PR` goal by the head of its
program (one meta dispatch per step; `RQ` absorption first at an `ite` block, so continuations are not copied);
`pq_run_split` splits `ite` blocks first (small continuations).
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

private theorem pq_bind_ps {β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} {k : ProcState → SailM β}
    (hk : ∀ v : ProcState, v.EL = EL0 → PQ W sX (fun r => P r ∧ Register.PSTATE.get r = v) Q (k v)) :
    PQ W sX P Q (readReg Register.PSTATE >>= k) :=
  pq_bind (rq_readReg _) (fun v s hs hP => hk v (hP.2 ▸ el0_of_execInvW hs) s hs hP)

private theorem procState_el0 (p : ProcState) (h : p.EL = EL0) : p = { p with EL := EL0 } := by
  cases p; cases h; rfl

/-- At an EL0 strong state, reading `PSTATE` returns a value whose `EL` field is syntactically `EL0`. -/
private theorem rq_readPS : RQ W sX (fun r => { Register.PSTATE.get r with EL := EL0 }) (readReg Register.PSTATE) :=
  fun s hs => by
    obtain ⟨t, h1, h2⟩ := rq_readReg (W := W) (sX := sX) Register.PSTATE s hs
    exact ⟨t, h1.trans (congrArg (fun p => EStateM.Result.ok p t) (procState_el0 _ (el0_of_execInvW hs))), h2⟩

private theorem dq_drawBool (n : Nat) :
    DQ W sX (do let l ← PreSail.occLabel n; undefined_bool_at l () : SailM Bool) := fun s _ => drawBool_ok n s

private theorem dq_drawBv (n w : Nat) :
    DQ W sX (do let l ← PreSail.occLabel n; undefined_bitvector_at l w : SailM (BitVec w)) := fun s _ => drawBv_ok n w s

private theorem occ_ok (n : Nat) : ∀ s, ∃ v t, (PreSail.occLabel n : SailM ChoiceLabel) s = .ok v t ∧ Frame s t :=
  fun s => ⟨_, _, rfl, frame_bump n s⟩

private theorem undefB_ok (l : ChoiceLabel) : ∀ s, ∃ v t, (undefined_bool_at l () : SailM Bool) s = .ok v t ∧ Frame s t :=
  fun s => ⟨_, s, rfl, Frame.refl s⟩

private theorem undefBv_ok (l : ChoiceLabel) (n : Nat) :
    ∀ s, ∃ v t, (undefined_bitvector_at l n : SailM (BitVec n)) s = .ok v t ∧ Frame s t :=
  fun s => ⟨_, s, rfl, Frame.refl s⟩

private theorem rq_map {α β : Type} (g : α → β) {f : Regs → α} {m : SailM α} (hm : RQ W sX f m) :
    RQ W sX (fun r => g (f r)) (g <$> m) := fun s hs => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  exact ⟨t, by simp only [Functor.map, EStateM.map, hrun], hf⟩

private theorem intdis0_lsb : Sail.BitVec.extractLsb (0#2 : BitVec 2) 1 1 = 0#1 := by decide
private theorem intdis0_join : BitVec.join1 [BitVec.access (0#2 : BitVec 2) 0] = 0#1 := by decide
private theorem intdis0_bit0 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#2 : BitVec 2) 0]) = 0#1 := by decide
private theorem intdis_bit0_of {b : BitVec 32} (h : _get_EDSCR_Type_INTdis b = 0#2) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access (_get_EDSCR_Type_INTdis b) 0]) = 0#1 := by rw [h]; decide
private theorem intdis_join_of {b : BitVec 32} (h : _get_EDSCR_Type_INTdis b = 0#2) :
    BitVec.join1 [BitVec.access (_get_EDSCR_Type_INTdis b) 0] = 0#1 := by rw [h]; decide
private theorem intdis_lsb_of {b : BitVec 32} (h : _get_EDSCR_Type_INTdis b = 0#2) :
    Sail.BitVec.extractLsb (_get_EDSCR_Type_INTdis b) 1 1 = 0#1 := by rw [h]; decide

/-- A query run from states with registers `r0`, with result postcondition `Q`. -/
private def PR (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (r0 : Regs) (Q : α → Prop) (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → s.regs = r0 → ∃ v t, m s = .ok v t ∧ Frame s t ∧ Q v

private theorem pq_of_pr {α : Type} {P : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    (h : ∀ r0, P r0 → PR W sX r0 (Q r0) m) : PQ W sX P Q m := fun s hs hP => h s.regs hP s hs rfl

private theorem pr_pure {α : Type} {r0 : Regs} {Q : α → Prop} {x : α} (h : Q x) : PR W sX r0 Q (pure x : SailM α) :=
  fun s _ _ => ⟨x, s, rfl, Frame.refl s, h⟩

private theorem pr_bind {α β : Type} {r0 : Regs} {Q : β → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : PR W sX r0 Q (k (f r0))) : PR W sX r0 Q (m >>= k) := fun s hs hr => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2, hQ⟩ := hk t (execInvW_frame hf hs) (hf.1 ▸ hr)
  refine ⟨v2, t2, ?_, hf.trans hf2, hQ⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun, hr, hrun2]

private theorem pr_bindD {α β : Type} {r0 : Regs} {Q : β → Prop} {m : SailM α} {k : α → SailM β}
    (hm : DQ W sX m) (hk : ∀ v, PR W sX r0 Q (k v)) : PR W sX r0 Q (m >>= k) := fun s hs hr => by
  obtain ⟨v, t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2, hQ⟩ := hk v t (execInvW_frame hf hs) (hf.1 ▸ hr)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2], hf.trans hf2, hQ⟩

private theorem pr_ite {α : Type} {r0 : Regs} {Q : α → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → PR W sX r0 Q a) (h2 : c = false → PR W sX r0 Q b) : PR W sX r0 Q (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem pr_bind_ite {α β : Type} {r0 : Regs} {Q : β → Prop} (c : Bool) {a b : SailM α} {k : α → SailM β}
    (h1 : c = true → PR W sX r0 Q (a >>= k)) (h2 : c = false → PR W sX r0 Q (b >>= k)) :
    PR W sX r0 Q ((if c then a else b) >>= k) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem pr_bind_assoc {α γ β : Type} {r0 : Regs} {Q : β → Prop} {m : SailM α}
    {f : α → SailM γ} {k : γ → SailM β} (h : PR W sX r0 Q (m >>= fun x => f x >>= k)) :
    PR W sX r0 Q ((m >>= f) >>= k) := by
  rw [bind_assoc]; exact h

/-- Last name component of an expression's head constant. -/
meta def esbHead (e : Lean.Expr) : String :=
  match e.consumeMData.getAppFn.constName? with
  | some (.str _ last) => last
  | _ => ""

/-- A labelled oracle draw `do let l ← occLabel n; undefined_* l ..`. -/
meta def esbIsDraw (x : Lean.Expr) : Bool :=
  let x := x.consumeMData
  esbHead x == "bind" && x.getAppNumArgs == 6 && esbHead x.getAppArgs[4]! == "occLabel"

/-- The IMPDEF answer for "Secure-only implementation" (one string-table walk, done once). -/
private theorem soi_eq : SecureOnlyImplementation () = (pure true : SailM Bool) := by
  simp only [SecureOnlyImplementation, __IMPDEF_boolean, ImpDefBool, String.reduceBEq, Bool.false_eq_true,
    ↓reduceIte]

/-- A program with a visible `assert false` (a dead branch) never absorbs as `RQ`: skip the attempt. -/
meta def esbHasAssertFalse (e : Lean.Expr) : Bool :=
  (e.find? fun x =>
    match x.getAppFn with
    | .const n _ => (n == ``ArmFull.assert || n == ``PreSail.assert) &&
        x.getAppArgs.any (·.isConstOf ``Bool.false)
    | _ => false).isSome

/-- Normalize a let / beta-redex program at the end of the goal's arguments; `none` if already normal. -/
meta def esbNorm (g : Lean.MVarId) (ty : Lean.Expr) : Lean.MetaM (Option Lean.MVarId) := do
  let m := ty.getAppArgs.back!.consumeMData
  let mut m' := m
  if m.isLet || m.isHeadBetaTarget then
    m' ← Lean.Meta.whnfCore m
  else if let some c := m.getAppFn.constName? then
    if ← Lean.Meta.isMatcher c then
      if let .reduced e ← Lean.Meta.reduceMatcher? m then m' := e
  if m' == m then return none
  return some (← g.replaceTargetDefEq (Lean.mkAppN ty.getAppFn (ty.getAppArgs.set! (ty.getAppNumArgs - 1) m')))

meta def esbGo (g : Lean.MVarId) (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) :=
  Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic t)

meta def esbUnfold (g : Lean.MVarId) (m : Lean.Expr) (what : String) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := do
  let some c := m.getAppFn.constName? | throwError "esb: {what} head {m.getAppFn}"
  if ← Lean.Meta.isMatcher c then return ← esbGo g (← `(tactic| split))
  unless c.getPrefix == `ArmFull.Functions || c.getPrefix == `ArmFull do throwError "esb: {what} head {c}"
  esbGo g (← `(tactic| (unfold $(Lean.mkIdent c):ident; try dsimp only)))

/-- One deterministic step on an `RQ` goal, dispatched on the program head. -/
meta def rqStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if let some g' ← esbNorm g ty then return [g']
  unless esbHead ty == "RQ" do throwError "rq: not RQ"
  let m := ty.getAppArgs.back!.consumeMData
  match esbHead m with
  | "pure" => esbGo g (← `(tactic| exact rq_pure _))
  | "bind" =>
    let x := m.getAppArgs[4]!.consumeMData
    if esbIsDraw x then
      esbGo g (← `(tactic| first | apply rq_bindD (drawBool_ok _) | apply rq_bindD (drawBv_ok _ _)))
    else match esbHead x with
      | "occLabel" => esbGo g (← `(tactic| apply rq_bindD (occ_ok _)))
      | "undefined_bool_at" => esbGo g (← `(tactic| apply rq_bindD (undefB_ok _)))
      | "undefined_bitvector_at" => esbGo g (← `(tactic| apply rq_bindD (undefBv_ok _ _)))
      | _ => esbGo g (← `(tactic| apply rq_bind))
  | "ite" => esbGo g (← `(tactic| apply rq_ite))
  | "map" => esbGo g (← `(tactic| apply rq_map))
  | "assert" => esbGo g (← `(tactic| exact fun s _ => ⟨s, rfl, Frame.refl s⟩))
  | "readReg" =>
    if (m.find? fun e => e.constName? == some ``Register.PSTATE).isSome then esbGo g (← `(tactic| exact rq_readPS))
    else esbGo g (← `(tactic| exact rq_readReg _))
  | "EL2Enabled" => esbGo g (← `(tactic| exact rq_el2))
  | "IsFeatureImplemented" => esbGo g (← `(tactic| exact rq_feat _))
  | "HaveEL" => esbGo g (← `(tactic| exact rq_haveEL _))
  | "Halted" => esbGo g (← `(tactic| exact rq_halted))
  | "EDSCR_read" => esbGo g (← `(tactic| exact rq_edscr))
  | "IsInHost" => esbGo g (← `(tactic| exact rq_isInHost))
  | _ => esbUnfold g m "RQ"

/-- One deterministic step on a `DQ` goal. -/
meta def dqStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if let some g' ← esbNorm g ty then return [g']
  if esbHead ty == "RQ" then return ← rqStep g
  unless esbHead ty == "DQ" do throwError "dq: not DQ"
  let m := ty.getAppArgs.back!.consumeMData
  match esbHead m with
  | "bind" => esbGo g (← `(tactic| apply dq_bind))
  | "ite" => esbGo g (← `(tactic| apply dq_ite))
  | "map" => esbGo g (← `(tactic| apply dq_map))
  | "occLabel" => esbGo g (← `(tactic| exact dq_occ _))
  | "undefined_bool_at" => esbGo g (← `(tactic| exact dq_undefBool _))
  | "undefined_bitvector_at" => esbGo g (← `(tactic| exact dq_undefBv _ _))
  | "SecureOnlyImplementation" => esbGo g (← `(tactic| exact dq_secureOnly))
  | "pure" | "assert" | "readReg" | "EL2Enabled" | "IsFeatureImplemented" | "HaveEL" | "Halted" | "EDSCR_read" | "IsInHost" =>
    esbGo g (← `(tactic| apply dq_of_rq))
  | _ => esbUnfold g m "DQ"

/-- Run a step function depth-first on the main goal to exhaustion; fails unless every goal closes. -/
meta def esbAll (step : Lean.MVarId → Lean.Elab.Tactic.TacticM (List Lean.MVarId)) : Lean.Elab.Tactic.TacticM Unit := do
  let mut todo := (← Lean.Elab.Tactic.getGoals)
  let mut fuel := 20000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      todo := (← step g) ++ rest
  unless todo.isEmpty do throwError "esb: out of fuel"
  Lean.Elab.Tactic.setGoals []

elab "rq_all" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  if esbHasAssertFalse ty then throwError "rq_all: dead assert"
  esbAll rqStep
elab "dq_all" : tactic => esbAll dqStep

/-- Prune a branch whose condition `hc` contradicts the context (closes the goal), else keep it simplified. -/
macro "pr_prune" : tactic => `(tactic| try simp (config := { decide := true }) only
  [*, EL0, EL1, EL2, EL3, intdis0_lsb, intdis0_bit0, intdis0_join, intdis_bit0_of, intdis_join_of, intdis_lsb_of, Bool.not_eq_true', Bool.and_eq_true,
   beq_iff_eq] at hc)

/-- One step on a `PR` goal; `none` at a leaf (`pure`). -/
meta def prStep (split : Bool) (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (Option (List Lean.MVarId)) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return some [(← g.intro1).2]
  if let some g' ← esbNorm g ty then return some [g']
  unless esbHead ty == "PR" do throwError "pr: not PR"
  let m := ty.getAppArgs.back!.consumeMData
  match esbHead m with
  | "pure" => return none
  | "ite" =>
    let c := m.getAppArgs[1]!
    if c.hasFVar || c.hasMVar then some <$> esbGo g (← `(tactic| (apply pr_ite <;> intro hc <;> try simp only [*, EL0, EL1, EL2, EL3, intdis0_lsb, intdis0_bit0, intdis0_join, intdis_bit0_of, intdis_join_of, intdis_lsb_of, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hc)))
    else some <$> esbGo g (← `(tactic| (apply pr_ite <;> intro hc <;> try exact absurd hc (by decide))))
  | "bind" =>
    let x := m.getAppArgs[4]!.consumeMData
    let dflt ← `(tactic| first | (apply pr_bind; (case hm => rq_all)) | (apply pr_bindD; (case hm => dq_all)))
    if esbIsDraw x then
      return some (← esbGo g (← `(tactic| first | apply pr_bindD (dq_drawBool _) | apply pr_bindD (dq_drawBv _ _))))
    match esbHead x with
    | "SecureOnlyImplementation" => some <$> esbGo g (← `(tactic| rw [soi_eq]))
    | "ExternalSecureInvasiveDebugEnabled" => some <$> esbGo g (← `(tactic| unfold ExternalSecureInvasiveDebugEnabled))
    | "occLabel" => some <$> esbGo g (← `(tactic| apply pr_bindD (dq_occ _)))
    | "undefined_bool_at" => some <$> esbGo g (← `(tactic| apply pr_bindD (dq_undefBool _)))
    | "undefined_bitvector_at" => some <$> esbGo g (← `(tactic| apply pr_bindD (dq_undefBv _ _)))
    | "ite" =>
      if split then some <$> esbGo g (← `(tactic| first | (apply pr_bind_ite <;> intro hc <;> try simp (config := { decide := true }) only [*, EL0, EL1, EL2, EL3, intdis0_lsb, intdis0_bit0, intdis0_join, intdis_bit0_of, intdis_join_of, intdis_lsb_of, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hc)))
      else some <$> esbGo g (← `(tactic| first | (apply pr_bind; (case hm => rq_all)) | (apply pr_bind_ite <;> intro hc <;> try simp (config := { decide := true }) only [*, EL0, EL1, EL2, EL3, intdis0_lsb, intdis0_bit0, intdis0_join, intdis_bit0_of, intdis_join_of, intdis_lsb_of, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hc)))
    | "bind" => some <$> esbGo g (← `(tactic| apply pr_bind_assoc))
    | _ => some <$> esbGo g dflt
  | _ => some <$> esbUnfold g m "PR"


/-- Step a `PR` goal depth-first; the `pure` leaves are left as goals. -/
meta def pqRunCore (split : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let mut todo := (← Lean.Elab.Tactic.getGoals)
  let mut leaves : Array Lean.MVarId := #[]
  let mut fuel := 20000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      match ← prStep split g with
      | some gs => todo := gs ++ rest
      | none => leaves := leaves.push g; todo := rest
  unless todo.isEmpty do throwError "pq_run: out of fuel"
  Lean.Elab.Tactic.setGoals leaves.toList

/-- `pq_run`: `RQ` absorption first at an `ite` block (no continuation copies); `pq_run_split`: split first. -/
elab "pq_run" : tactic => pqRunCore false
elab "pq_run_split" : tactic => pqRunCore true


end

end IsaWitness.Std.Cycle.Proof
