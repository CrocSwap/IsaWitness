module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Run
import IsaWitness.ModelIface.Arch.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Translate.Internal.Draws

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem Frame.refl (s : State) : Frame s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : State} (h1 : Frame s t) (h2 : Frame t u) : Frame s u := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1, g2.trans g1⟩

theorem Runs.mono {α : Type} {m : SailM α} {s : State} {P Q : α → State → Prop} (h : Runs m s P)
    (hPQ : ∀ v t, P v t → Q v t) : Runs m s Q := by
  obtain ⟨v, t, h1, h2⟩ := h; exact ⟨v, t, h1, hPQ v t h2⟩

theorem Runs.pure {α : Type} {v : α} {s : State} {P : α → State → Prop} (h : P v s) :
    Runs (Pure.pure v : SailM α) s P := ⟨v, s, rfl, h⟩

theorem Runs.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} {P : β → State → Prop}
    (h : Runs x s (fun a t => Runs (f a) t P)) : Runs (x >>= f) s P := by
  obtain ⟨a, t, h1, v, u, h2, h3⟩ := h
  exact ⟨v, u, by simp only [Bind.bind, EStateM.bind, h1, h2], h3⟩

theorem Runs.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s : State} {P : α → State →
    Prop}
    (hx : c → Runs x s P) (hy : ¬c → Runs y s P) : Runs (if c then x else y) s P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem Runs.assert {c : Bool} {msg : String} {s : State} {P : Unit → State → Prop} (hc : c = true)
    (h : P () s) : Runs (ArmFull.assert c msg) s P := by
  subst hc; exact ⟨(), s, rfl, h⟩

theorem Runs.quiet {α : Type} {m : SailM α} (hq : Quiet m) {s : State} {P : α → State → Prop}
    (h : ∀ v, P v s) : Runs m s P := by
  obtain ⟨v, hv⟩ := hq s; exact ⟨v, s, hv, h v⟩

theorem Runs.occLabel (n : Nat) {s : State} {P : ChoiceLabel → State → Prop}
    (h : ∀ l t, Frame s t → P l t) : Runs (PreSail.occLabel n : SailM ChoiceLabel) s P :=
  ⟨_, _, rfl, h _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Runs.regsVal {α : Type} {m : SailM α} {s0 s : State} {v : α} (hm : RegsVal m s0 v)
    (hs : s.regs = s0.regs) {P : α → State → Prop} (h : P v s) : Runs m s P :=
  ⟨v, s, hm s hs, h⟩


theorem FrameOk.ofQuiet {α : Type} {m : SailM α} (h : Quiet m) : FrameOk m := fun t => by
  obtain ⟨v, hv⟩ := h t; exact ⟨v, t, hv, Frame.refl t⟩

theorem FrameOk.occ (n : Nat) : FrameOk (PreSail.occLabel n : SailM ChoiceLabel) := fun _ =>
  ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem FrameOk.bind {α β : Type} {x : SailM α} {f : α → SailM β} (hx : FrameOk x) (hf : ∀ a,
    FrameOk (f a)) :
    FrameOk (x >>= f) := fun t => by
  obtain ⟨a, t1, h1, f1⟩ := hx t
  obtain ⟨b, t2, h2, f2⟩ := hf a t1
  exact ⟨b, t2, by simp only [Bind.bind, EStateM.bind, h1, h2], f1.trans f2⟩

theorem FrameOk.map {α β : Type} {x : SailM α} (g : α → β) (hx : FrameOk x) : FrameOk (g <$> x) :=
    fun t => by
  obtain ⟨a, t1, h1, f1⟩ := hx t
  exact ⟨g a, t1, by simp only [Functor.map, EStateM.map, h1], f1⟩

macro "frame_tac" : tactic => `(tactic| repeat (first
  | exact FrameOk.occ _ | (refine FrameOk.ofQuiet ?_; quiet_tac; done) | refine FrameOk.map _ ?_
  | refine FrameOk.bind ?_ (fun _ => ?_)))

theorem Runs.frameOk {α : Type} {m : SailM α} (hm : FrameOk m) {s : State} {P : α → State → Prop}
    (h : ∀ v t, Frame s t → P v t) : Runs m s P := by
  obtain ⟨v, t, h1, f1⟩ := hm s; exact ⟨v, t, h1, h v t f1⟩

theorem Runs.regsRuns {α : Type} {m : SailM α} {s0 s : State} {Q : α → Prop} (hm : RegsRuns m s0 Q)
    (hs : s.regs = s0.regs) {P : α → State → Prop} (h : ∀ v t, Frame s t → Q v → P v t) : Runs m s P
        := by
  obtain ⟨v, t, h1, f1, q⟩ := hm s hs; exact ⟨v, t, h1, h v t f1 q⟩

theorem RegsVal.toRuns {α : Type} {m : SailM α} {s0 : State} {v : α} (h : RegsVal m s0 v) : RegsRuns
    m s0 (· = v) :=
  fun t ht => ⟨v, t, h t ht, Frame.refl t, rfl⟩

theorem Runs.regsFrameOk {α : Type} {m : SailM α} {s0 s : State} (hm : RegsFrameOk m s0) (hs :
    s.regs = s0.regs)
    {P : α → State → Prop} (h : ∀ v t, Frame s t → P v t) : Runs m s P := by
  obtain ⟨v, t, h1, f1⟩ := hm s hs; exact ⟨v, t, h1, h v t f1⟩

theorem Frame.ev {s t : State} (h : Frame s t) : FrameEv s t [] := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨a, b, by rw [c, List.append_nil], d, e, f, g⟩

theorem FrameEv.trans {s t u : State} {e1 e2 : List Event} (h1 : FrameEv s t e1) (h2 : FrameEv t u
    e2) :
    FrameEv s u (e1 ++ e2) := by
  obtain ⟨a1, b1, c1, d1, e1', f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2', f2, g2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, by rw [c2, c1, List.append_assoc], d2.trans d1, e2'.trans e1',
      f2.trans f1,
    g2.trans g1⟩

/-! ## Early-return computations (`SailME`) -/

theorem RunsE.pure {ε α : Type} {v : α} {s : State} {Pok : α → State → Prop} {Pth : ε → State →
    Prop}
    (h : Pok v s) : RunsE (Pure.pure v : SailME ε α) s Pok Pth := ⟨Except.ok v, s, rfl, h⟩

theorem RunsE.throw {ε α : Type} {e : ε} {s : State} {Pok : α → State → Prop} {Pth : ε → State →
    Prop}
    (h : Pth e s) : RunsE (SailME.throw e : SailME ε α) s Pok Pth := ⟨Except.error (Sum.inr e), s,
        rfl, h⟩

theorem RunsE.bind {ε α β : Type} {x : SailME ε α} {f : α → SailME ε β} {s : State} {Pok : β → State
    → Prop}
    {Pth : ε → State → Prop} (h : RunsE x s (fun a t => RunsE (f a) t Pok Pth) Pth) :
    RunsE (x >>= f) s Pok Pth := by
  obtain ⟨r, t, h1, h2⟩ := h
  rcases r with _ | a
  · rename_i e
    rcases e with e | e
    · exact h2.elim
    · exact ⟨Except.error (Sum.inr e), t, by
        simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.bind] at h1 ⊢
        rw [h1]; rfl, h2⟩
  · obtain ⟨r2, t2, h3, h4⟩ := h2
    exact ⟨r2, t2, by
      simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.bind] at h1 h3 ⊢
      rw [h1]; exact h3, h4⟩

theorem RunsE.lift {ε α : Type} {m : SailM α} {s : State} {Pok : α → State → Prop} {Pth : ε → State
    → Prop}
    (h : Runs m s Pok) : RunsE (liftM m : SailME ε α) s Pok Pth := by
  obtain ⟨v, t, h1, h2⟩ := h
  exact ⟨Except.ok v, t, by
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
        Functor.map,
      EStateM.map, h1], h2⟩

theorem RunsE.ite {ε α : Type} {c : Prop} [Decidable c] {x y : SailME ε α} {s : State} {Pok : α →
    State → Prop}
    {Pth : ε → State → Prop} (hx : c → RunsE x s Pok Pth) (hy : ¬c → RunsE y s Pok Pth) :
    RunsE (if c then x else y) s Pok Pth := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem RunsE.mono {ε α : Type} {m : SailME ε α} {s : State} {P Q : α → State → Prop} {R S : ε →
    State → Prop}
    (h : RunsE m s P R) (hPQ : ∀ v t, P v t → Q v t) (hRS : ∀ e t, R e t → S e t) : RunsE m s Q S :=
        by
  obtain ⟨r, t, h1, h2⟩ := h
  refine ⟨r, t, h1, ?_⟩
  rcases r with (e | e) | a
  · exact h2.elim
  · exact hRS _ _ h2
  · exact hPQ _ _ h2

/-- One iteration of a fuel-bounded `repeat … until` loop in `SailME`. -/
theorem RunsE.untilStep {ε α : Type} (n : Nat) {cond : α → SailME ε Bool} {init : α} {f : α → SailME
    ε α}
    {s : State} {Pok : α → State → Prop} {Pth : ε → State → Prop}
    (h : RunsE (f init) s (fun x t => RunsE (cond x) t
      (fun b u => if b then Pok x u else RunsE (sailUntilFuelM n cond x f) u Pok Pth) Pth) Pth) :
    RunsE (sailUntilFuelM (n + 1) cond init f) s Pok Pth := by
  simp only [sailUntilFuelM]
  refine RunsE.bind (RunsE.mono h (fun x t hx => ?_) (fun _ _ h => h))
  refine RunsE.bind (RunsE.mono hx (fun b u hb => ?_) (fun _ _ h => h))
  cases b
  · exact hb
  · exact RunsE.pure hb

theorem FrameOk.unkBits (n : Nat) : FrameOk (__UNKNOWN_bits n) := by
    unfold __UNKNOWN_bits; frame_tac
theorem FrameOk.unkTTW : FrameOk (__UNKNOWN_TTWState ()) := by unfold __UNKNOWN_TTWState; frame_tac
theorem FrameOk.unkAD : FrameOk (__UNKNOWN_AddressDescriptor ()) := by
  unfold __UNKNOWN_AddressDescriptor; frame_tac

theorem FrameOk.undefAD (l : ChoiceLabel) : FrameOk (undefined_AddressDescriptor l ()) := by
  unfold undefined_AddressDescriptor; frame_tac
theorem FrameOk.undefBvAt (l : ChoiceLabel) (n : Nat) : FrameOk (undefined_bitvector_at l n) := by
  unfold undefined_bitvector_at; frame_tac
theorem FrameOk.undefBool (l : ChoiceLabel) : FrameOk (undefined_bool_at l ()) := by
  unfold undefined_bool_at; frame_tac
theorem FrameOk.undefFR (l : ChoiceLabel) : FrameOk (undefined_FaultRecord l ()) := by
  unfold undefined_FaultRecord; frame_tac
theorem FrameOk.undefTLBC (l : ChoiceLabel) : FrameOk (undefined_TLBContext l ()) := by
  unfold undefined_TLBContext; frame_tac
theorem FrameOk.undefTLBR (l : ChoiceLabel) : FrameOk (undefined_TLBRecord l ()) := by
  unfold undefined_TLBRecord; frame_tac
theorem FrameOk.undefDT (l : ChoiceLabel) : FrameOk (undefined_DescriptorType l ()) := by
  unfold undefined_DescriptorType; frame_tac

theorem RunsE.map {ε α β : Type} (g : α → β) {x : SailME ε α} {s : State} {Pok : β → State → Prop}
    {Pth : ε → State → Prop} (h : RunsE x s (fun a t => Pok (g a) t) Pth) : RunsE (g <$> x) s Pok
        Pth := by
  obtain ⟨r, t, h1, h2⟩ := h
  rcases r with (e | e) | a
  · exact h2.elim
  · exact ⟨Except.error (Sum.inr e), t, by
      simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, EStateM.bind] at h1 ⊢
      rw [h1]; rfl, h2⟩
  · exact ⟨Except.ok (g a), t, by
      simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, EStateM.bind] at h1 ⊢
      rw [h1]; rfl, h2⟩

/-- An early return preceded by fresh UNKNOWN values (the model's `throw` idiom): throws `e` after a
  frame. -/
theorem RunsE.liftFrame {ε α : Type} {m : SailM α} (hm : FrameOk m) {s : State} {Pok : α → State →
    Prop}
    {Pth : ε → State → Prop} (h : ∀ v t, Frame s t → Pok v t) : RunsE (liftM m : SailME ε α) s Pok
        Pth :=
  RunsE.lift (Runs.frameOk hm h)



/-- Running an early-return block: a returned value and an early-returned value are both results. -/
theorem Runs.run {α : Type} {m : SailME α α} {s : State} {P : α → State → Prop} (h : RunsE m s P P)
    :
    Runs (ArmFull.SailME.run m) s P := by
  obtain ⟨r, t, h1, h2⟩ := h
  rcases r with (e | e) | a
  · exact h2.elim
  · exact ⟨e, t, by
      simp only [ArmFull.SailME.run, PreSail.PreSailME.run, Bind.bind, EStateM.bind, h1]; rfl, h2⟩
  · exact ⟨a, t, by
      simp only [ArmFull.SailME.run, PreSail.PreSailME.run, Bind.bind, EStateM.bind, h1]; rfl, h2⟩

end IsaWitness.Std.Translate.Proof
