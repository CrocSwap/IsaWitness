/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.QuietPollDefs
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame

/-!
# A pending interrupt is found by the survey

At EL0, with a physical interrupt pending in the GIC and PSTATE.I
open, `TakePendingInterrupts` cannot answer "nothing taken" (`poll_takes_of_virtual`), because
the physical survey reports the IRQ (`survey_irq`). That the virtual survey reports nothing is a
hypothesis here; `Release.Export.InterruptTaken` supplies it. FEAT_TME is absent. An error of the
model is not excluded.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception.IntHookEl0
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace IsaWitness.ModelIface.Arch.Export.InterruptSurvey

/-- From the registers of `s`, every successful run of `m` keeps them and its result has `Q`. -/
def Runs {α : Type} (s : IsaWitness.Std.State) (m : SailM α) (Q : α → Prop) : Prop :=
  ∀ t v u, t.regs = s.regs → m t = .ok v u → u.regs = s.regs ∧ Q v

variable {α β : Type} {s : IsaWitness.Std.State}

theorem Runs.bind {m : SailM α} {k : α → SailM β} {R : β → Prop} (Q : α → Prop)
    (hm : Runs s m Q) (hk : ∀ a, Q a → Runs s (k a) R) : Runs s (m >>= k) R := by
  intro t v u e h
  cases r : m t with
  | ok a mid =>
    simp only [Bind.bind, EStateM.bind, r] at h
    obtain ⟨e', q⟩ := hm t a mid e r
    exact hk a q mid v u e' h
  | error _ _ => simp only [Bind.bind, EStateM.bind, r] at h; cases h

theorem Runs.pure {v : α} {Q : α → Prop} (h : Q v) : Runs s (Pure.pure v) Q := by
  intro t w u e r
  change EStateM.Result.ok v t = .ok w u at r
  cases r
  exact ⟨e, h⟩

theorem Runs.read {r : ArmFull.RegisterRef α} : Runs s (readReg r) (fun v => v = r.get s.regs) := by
  intro t v u e h
  change EStateM.Result.ok (r.get t.regs) t = .ok v u at h
  cases h
  exact ⟨e, by rw [e]⟩

theorem Runs.frame {m : SailM α} (h : RegsFrameOk m s) : Runs s m (fun _ => True) := by
  intro t v u e r
  obtain ⟨w, x, run, fr⟩ := h t e
  rw [run] at r; cases r
  exact ⟨fr.1.trans e, trivial⟩

theorem Runs.ite {c : Prop} [Decidable c] {a b : SailM α} {Q : α → Prop}
    (ha : c → Runs s a Q) (hb : ¬c → Runs s b Q) : Runs s (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem Runs.weaken {m : SailM α} {P Q : α → Prop} (h : Runs s m P) (i : ∀ a, P a → Q a) :
    Runs s m Q := fun t v u e r => ⟨(h t v u e r).1, i v (h t v u e r).2⟩

/-- The mask leaves IRQ open. -/
def Open (m : BitVec 3) : Prop := m.getLsbD 1 = false

theorem Open.and {m : BitVec 3} (h : Open m) (x : BitVec 3) : Open (m &&& x) := by
  simp [Open] at *; simp [h]

theorem Open.bit (d f : BitVec 1) : Open (d +++ (0#1 +++ f)) := by
  revert d f; unfold Open; decide

theorem Open.zero {m : BitVec 3} (h : Open m) : Open (BitVec.update m 1 (Bit 0#1)) := by
  revert m; unfold Open; decide +kernel

theorem Open.other {m : BitVec 3} (h : Open m) : Open (BitVec.update m 0 (Bit 0#1)) := by
  revert m; unfold Open; decide +kernel

/-- One effect whose result does not matter. -/
local macro "skip_run" : tactic =>
  `(tactic| refine Runs.bind _ (Runs.frame (by repeat rframe_step)) fun _ _ => ?_)

theorem taken_bit (se fiq : BitVec 1) (m : BitVec 3) (h : Open m) :
    (BitVec.setWidth 1 (BitVec.join1
      [BitVec.access (((se +++ 1#1) +++ fiq) &&& (Complement.complement m)) 1]) == 1#1) = true := by
  revert se fiq m; unfold Open; decide +kernel

/-- With an interrupt pending and PSTATE.I open, the physical survey at EL0 reports the IRQ. -/
theorem survey_irq (user : Debug.UserCtx s) (mask : BitVec 3) (op : Open mask)
    (pend : (Register.__GIC_Pending.get s.regs).isSome = true) :
    Runs s (AArch64_PendingUnmaskedPhysicalInterrupts mask) (fun v => v.2.1 = true) := by
  have el0 : (Register.PSTATE.get s.regs).EL = EL0 := user.el0
  have hs := sctlr1_rframe s user.el0 user.noAArch32Above user.aa64el0
  have hn := RegsFrameOk.ofFrameOk (s0 := s) t_nmi
  have hv := RegsFrameOk.ofFrameOk (s0 := s) t_vhe
  have he := RegsFrameOk.ofFrameOk (s0 := s) FrameOk.el2En
  have h3 := RegsFrameOk.ofFrameOk (s0 := s) (FrameOk.haveEL EL3)
  have rP : RegsFrameOk (readReg Register.PSTATE : SailM ProcState) s :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have rH : RegsFrameOk (readReg Register.HCR_EL2 : SailM (BitVec 64)) s :=
    RegsFrameOk.ofFrameOk fun t => ⟨_, t, rfl, Frame.refl t⟩
  have irq : Runs s (IRQPending ()) (fun v => v.1 = true) := by
    unfold IRQPending __GIC_InterruptPending
    refine Runs.bind (fun b => b = true) (Runs.bind _ Runs.read fun a ha => Runs.pure ?_)
      fun a ha => Runs.pure ha
    subst ha
    cases h : Register.__GIC_Pending.get s.regs with
    | none => rw [h] at pend; cases pend
    | some _ => rfl
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  iterate 4 skip_run
  refine Runs.bind _ irq ?_
  rintro ⟨i, inmi⟩ hi
  dsimp only at hi
  subst hi
  dsimp only [FIQPending, IsPhysicalSErrorPending]
  iterate 2 skip_run
  refine Runs.bind (fun p => Open p.2) (Runs.ite (fun _ => ?_) fun _ => Runs.pure op) ?_
  · iterate 4 skip_run
    refine Runs.pure ?_
    dsimp only
    split
    · simp only [Bool.false_eq_true, ite_false]
      split
      · exact op.zero
      · exact op
    · exact op
  rintro ⟨allint, m⟩ hm
  dsimp only at hm ⊢
  skip_run
  refine Runs.bind Open (Runs.ite (fun _ => ?_) fun _ => Runs.pure hm) ?_
  · iterate 3 skip_run
    refine Runs.bind (fun b => b = true) ?_ ?_
    · refine Runs.bind _ Runs.read ?_
      rintro _ rfl
      refine Runs.bind (fun b => b = true) (Runs.pure (by rw [el0]; rfl)) ?_
      rintro _ rfl
      exact Runs.pure rfl
    · rintro _ rfl
      exact Runs.pure (hm.and _)
  intro m2 h2
  skip_run
  refine Runs.bind Open (Runs.ite (fun _ => ?_) fun _ => Runs.pure h2) ?_
  · refine Runs.bind _ Runs.read ?_
    rintro _ rfl
    rw [ite_eq_left (by rw [el0]; rfl)]
    iterate 3 skip_run
    exact Runs.pure (h2.and _)
  intro m3 h3'
  refine Runs.bind (fun b => b = false) ?_ ?_
  · refine Runs.bind _ Runs.read ?_
    rintro _ rfl
    refine Runs.bind (fun b => b = false) (Runs.pure (by rw [el0]; rfl)) ?_
    rintro _ rfl
    exact Runs.pure rfl
  rintro _ rfl
  refine Runs.bind Open (Runs.pure h3') ?_
  intro m4 h4
  exact Runs.pure (taken_bit _ _ m4 h4)

theorem never_false {m : SailM α} (a b : IsaWitness.Std.State) :
    (m >>= fun _ => (Pure.pure true : SailM Bool)) a ≠ .ok false b := by
  intro h
  cases r : m a with
  | ok v mid => simp only [Bind.bind, EStateM.bind, r] at h; cases h
  | error _ _ => simp only [Bind.bind, EStateM.bind, r] at h; cases h

/-- With an IRQ pending and PSTATE.I open, the poll at EL0 cannot answer "nothing taken". -/
theorem poll_takes_of_virtual (s : IsaWitness.Std.State) (req : InterruptReq)
    (user : Debug.UserCtx s) (noTme : featureAt s.regs .FEAT_TME = false)
    (op : s.regs.PSTATE.I = 0#1)
    (pend : (Register.__GIC_Pending.get s.regs).isSome = true) (want : req.take_IRQ = true)
    (virtual : ∀ t mask, Same s t →
      Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t (false, false, false))
    (t : IsaWitness.Std.State) : TakePendingInterrupts req s ≠ .ok false t := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64) (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have tme : ∀ t, Same s t → Keeps (HaveTME ()) t false := by
    intro t same
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    unfold HaveTME
    exact (show featureAt t.regs .FEAT_TME = false by rwa [same.1]) ▸
      isFeatureImplemented_query .FEAT_TME t
  have physical : ∀ t mask, Open mask → Same s t → ∃ a b,
      Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t (a, true, b) := by
    intro t mask op same
    obtain ⟨⟨a, i, b⟩, kept⟩ := IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have ⟨out, result, _⟩ := kept
    have hi : i = true := (survey_irq user mask op pend t _ out same.1 result).2
    subst hi
    exact ⟨a, b, kept⟩
  have open_bits : Open (s.regs.PSTATE.A +++ (s.regs.PSTATE.I +++ s.regs.PSTATE.F)) := by
    rw [op]; exact Open.bit _ _
  suffices H : LeadFrom s (TakePendingInterrupts req) s (fun Y => ∀ a b, Y a ≠ .ok false b) by
    obtain ⟨Y, u, hY, _, run⟩ := H ⟨rfl, rfl, rfl, rfl⟩
    rw [run]; exact hY u t
  have rd : ∀ t, Same s t → Keeps (readReg Register.PSTATE : SailM ProcState) t s.regs.PSTATE := by
    intro t same
    exact ⟨t, by rw [← same.1]; rfl, rfl, rfl, rfl, rfl⟩
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  iterate 3 refine leadFrom_bindv (fun e => rd _ e) fun _ => ?_
  refine leadFrom_bindv (fun e => virtual _ _ e) fun _ => ?_
  iterate 3 refine leadFrom_bindv (fun e => rd _ e) fun _ => ?_
  intro same
  obtain ⟨a, b, kept⟩ := physical _ _ open_bits same
  revert same
  refine leadFrom_bindv (fun _ => kept) fun _ => ?_
  simp only [want, Bool.not_true, Bool.false_eq_true, ite_false, ite_self, Bool.or_true,
    Bool.true_or, ite_true, bind_assoc, pure_bind]
  refine leadFrom_bindv (fun e => tme _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]
  refine leadFrom_refl fun x y => ?_
  split <;> exact never_false x y

end IsaWitness.ModelIface.Arch.Export.InterruptSurvey
