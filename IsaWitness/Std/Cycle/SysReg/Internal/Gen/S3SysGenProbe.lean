module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Proof.S3SysTrap128
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Model.Closure.Core
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Model.Summary.Gen
public meta import Lean

/-!
# S3 rows 5-8: the generator's rule layer

One program property `G Pre Is Iw E m` ("from `Pre`, normal results land in `Is`, untaken errors in `Iw`, taken ones
in `E`") of which modsys's `Ps`/`Pt`/`Pw` are the three instances, and `GE` for `SailME` early-return blocks, whose
`.inl` channel carries a caught model error to `SailME.run`. Structural rules are stated once over `G`/`GE`; the
head rules are modsys's per-mode ones, lifted by `g_of_ps`/`g_of_pt`/`g_of_pw`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

theorem g_iff {Pre Is Iw E : State → Prop} {α : Type} {m : SailM α} :
    G Pre Is Iw E m ↔ ∀ s, Pre s → RunOK2 Is Iw E (m s) := Iff.rfl

theorem ge_iff {Pre Is Iw E : State → Prop} {ε α : Type} {m : SailME ε α} :
    GE Pre Is Iw E m ↔ ∀ s, Pre s → RunOK2E Is Iw E (ExceptT.run m s) := Iff.rfl

variable {Pre Pre' Is Is' Iw E : State → Prop}

/-! ## The three modes -/

variable {W : Footprint} {sX : State}

theorem le_execW {s : State} (h : ExecInvW W sX s) : ExecW sX s := h.1.1

theorem g_of_ps {α : Type} {m : SailM α} (h : Ps W sX m) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) m := ps_iff.1 h
theorem g_of_pt {α : Type} {m : SailM α} (h : Pt W sX m) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m := pt_iff.1 h
theorem g_of_pw {α : Type} {m : SailM α} (h : Pw W sX m) :
    G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m := fun s hs => (runOK2_self _).2 (pw_iff.1 h s hs)
theorem ps_of_g {α : Type} {m : SailM α} (h : G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) m) :
    Ps W sX m := ps_iff.2 h
theorem pt_of_g {α : Type} {m : SailM α} (h : G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m) :
    Pt W sX m := pt_iff.2 h
theorem pw_of_g {α : Type} {m : SailM α} (h : G (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m) :
    Pw W sX m := pw_iff.2 fun s hs => (runOK2_self _).1 (h s hs)

/-! ## Weakening -/

theorem g_pre {α : Type} {m : SailM α} (hle : ∀ s, Pre s → Pre' s) (h : G Pre' Is Iw E m) : G Pre Is Iw E m :=
  fun s hs => h s (hle s hs)

theorem g_post {α : Type} {m : SailM α} (hle : ∀ s, Is s → Is' s) (h : G Pre Is Iw E m) : G Pre Is' Iw E m :=
  fun s hs => by
    have h0 := h s hs
    generalize m s = r at h0 ⊢
    rcases r with ⟨_, t⟩ | ⟨e, t⟩
    · exact hle t h0
    · cases e <;> exact h0

theorem ge_pre {ε α : Type} {m : SailME ε α} (hle : ∀ s, Pre s → Pre' s) (h : GE Pre' Is Iw E m) :
    GE Pre Is Iw E m := fun s hs => h s (hle s hs)

/-! ## `SailM` structure -/

theorem g_pure {α : Type} (a : α) (hle : ∀ s, Pre s → Is s) : G Pre Is Iw E (pure a : SailM α) := hle

theorem g_bind {α β : Type} {a : SailM α} {k : α → SailM β} (ha : G Pre Is Iw E a) (hk : ∀ v, G Is Is' Iw E (k v)) :
    G Pre Is' Iw E (a >>= k) := fun s hs => by
  have h0 := ha s hs
  show RunOK2 Is' Iw E (EStateM.bind a k s)
  simp only [EStateM.bind]
  generalize a s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · exact hk v t h0
  · cases e <;> exact h0

theorem g_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : G Pre Is Iw E p) (hq : G Pre Is Iw E q) :
    G Pre Is Iw E (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem g_dite {α : Type} (c : Prop) [Decidable c] {p : c → SailM α} {q : ¬ c → SailM α}
    (hp : ∀ h, G Pre Is Iw E (p h)) (hq : ∀ h, G Pre Is Iw E (q h)) : G Pre Is Iw E (if h : c then p h else q h) := by
  split
  · exact hp _
  · exact hq _

theorem g_map {α β : Type} (f : α → β) {p : SailM α} (hp : G Pre Is Iw E p) :
    G Pre Is Iw E (f <$> p) := fun s hs => by
  have h0 := hp s hs
  show RunOK2 Is Iw E (EStateM.map f p s)
  simp only [EStateM.map]
  generalize p s = r at h0 ⊢
  rcases r with ⟨v, t⟩ | ⟨e, t⟩
  · exact h0
  · cases e <;> exact h0

theorem g_ndrec {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : G Pre Is Iw E m) :
    G Pre Is Iw E (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by
  subst h; exact hm

/-- `PSTATE.EL` pruning: a `PSTATE` read from an EL0 state hands the continuation `EL = 0`. -/
theorem g_readPSTATE_bind {β : Type} {k : ProcState → SailM β} (hEL : ∀ s, Pre s → s.regs.PSTATE.EL = 0#2)
    (hk : ∀ v, v.EL = 0#2 → G Pre Is Iw E (k v)) : G Pre Is Iw E (readReg Register.PSTATE >>= k) :=
  fun s hs => hk _ (hEL s hs) s hs

/-- `HaveEL EL3` reads implementation parameters only; the signed `NonSecureCycle` (in `CycleExecReady`) says EL3 is
implemented, so a bound `HaveEL EL3` is `true`. -/
theorem g_haveEL3_bind {β : Type} {k : Bool → SailM β}
    (h3 : ∀ s, Pre s → IsaWitness.Std.Regime.haveEL s.regs EL3 = true)
    (hk : G Pre Is Iw E (k true)) : G Pre Is Iw E (HaveEL EL3 >>= k) := fun s hs => by
  show RunOK2 Is Iw E (EStateM.bind (HaveEL EL3) k s)
  simp only [EStateM.bind, IsaWitness.Std.Regime.haveEL_run, h3 s hs]
  exact hk s hs

theorem haveEL3_of_execW {s : State} (h : ExecW sX s) : IsaWitness.Std.Regime.haveEL s.regs EL3 = true := by
  have h' := ((cycleExecReady_iff s).1 h.1).2
  unfold NonSecureCycle at h'
  exact h'.2.1
theorem haveEL3_of_execInvW {s : State} (h : ExecInvW W sX s) : IsaWitness.Std.Regime.haveEL s.regs EL3 = true :=
  haveEL3_of_execW h.1.1

/-! ### Constant configuration queries (fixed by the cycle invariants) -/

theorem g_const_bind {α β : Type} {m : SailM α} {k : α → SailM β} (c : α)
    (hm : ∀ s, Pre s → m s = .ok c s) (hk : G Pre Is Iw E (k c)) : G Pre Is Iw E (m >>= k) := fun s hs => by
  show RunOK2 Is Iw E (EStateM.bind m k s)
  simp only [EStateM.bind, hm s hs]
  exact hk s hs

theorem ge_const_bind {ε α β : Type} {m : SailM α} {k : α → SailME ε β} (c : α)
    (hm : ∀ s, Pre s → m s = .ok c s) (hk : GE Pre Is Iw E (k c)) :
    GE Pre Is Iw E ((monadLift m : SailME ε α) >>= k) := fun s hs => by
  show RunOK2E Is Iw E (EStateM.bind (EStateM.map Except.ok m) (ExceptT.bindCont k) s)
  simp only [EStateM.bind, EStateM.map, hm s hs]
  exact hk s hs

theorem userCtx_of_execW {s : State} (h : ExecW sX s) : Debug.UserCtx s := ((cycleExecReady_iff s).1 h.1).1.user

theorem rme_of_execW {s : State} (h : ExecW sX s) : featureAt s.regs .FEAT_RME = false := by
  have h' := ((cycleExecReady_iff s).1 h.1).2
  unfold NonSecureCycle at h'
  exact h'.1

theorem haveAArch64_of_execW {s : State} (h : ExecW sX s) : IsaWitness.Std.Regime.haveAArch64 s.regs = true := by
  unfold IsaWitness.Std.Regime.haveAArch64; simp [(userCtx_of_execW h).aa64el0]

theorem cHaveRME {s : State} (h : ExecW sX s) : HaveRME () s = .ok false s := by
  unfold HaveRME; rw [IsaWitness.Std.feature_run, rme_of_execW h]

theorem cHaveAArch64 {s : State} (h : ExecW sX s) : HaveAArch64 () s = .ok true s := by
  rw [IsaWitness.Std.Regime.haveAArch64_run, haveAArch64_of_execW h]

theorem cHaveEL3 {s : State} (h : ExecW sX s) : HaveEL EL3 s = .ok true s := by
  rw [IsaWitness.Std.Regime.haveEL_run]
  have h' := ((cycleExecReady_iff s).1 h.1).2
  unfold NonSecureCycle at h'
  rw [h'.2.1]

/-- `ExecFrame` pins `FEAT_TME = false` (as in l6-2's `ps_checkSystemAccess`). -/
theorem cHaveTME {s : State} (h : ExecW sX s) : HaveTME () s = .ok false s := by
  have hf := h.2.1
  unfold ExecFrame CycleSynchronousEntryConfig at hf
  have hNoTme : featureAt s.regs .FEAT_TME = false := hf.1.2.1
  unfold HaveTME; rw [IsaWitness.Std.feature_run, hNoTme]

theorem cUsingAArch32 {s : State} (h : ExecW sX s) : UsingAArch32 () s = .ok false s := by
  have a64 := haveAArch64_of_execW h
  have nrw := (userCtx_of_execW h).aarch64
  cases feature : featureAt s.regs .FEAT_AA32EL0 <;>
    simp [UsingAArch32, HaveAArch32, IsaWitness.Std.Regime.haveAArch64_run,
      bind, EStateM.bind, PreSail.readReg_apply, nrw, a64, feature, ArmFull.assert, PreSail.assert, pure, EStateM.pure]

/-! ### Monad normalisation at the head (exposes a query bound inside a compound first action) -/

theorem g_bind_assoc {α β γ : Type} {m : SailM α} {f : α → SailM β} {k : β → SailM γ}
    (h : G Pre Is Iw E (m >>= fun x => f x >>= k)) : G Pre Is Iw E ((m >>= f) >>= k) := by
  rwa [bind_assoc]

theorem g_ite_bind {α β : Type} (c : Prop) [Decidable c] {a b : SailM α} {k : α → SailM β}
    (h : G Pre Is Iw E (if c then a >>= k else b >>= k)) : G Pre Is Iw E ((if c then a else b) >>= k) := by
  rw [show ((if c then a else b) >>= k) = (if c then a >>= k else b >>= k) by split <;> rfl]; exact h

theorem g_dite_bind {α β : Type} (c : Prop) [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    {k : α → SailM β} (h : G Pre Is Iw E (if hc : c then a hc >>= k else b hc >>= k)) :
    G Pre Is Iw E ((if hc : c then a hc else b hc) >>= k) := by
  rw [show ((if hc : c then a hc else b hc) >>= k) = (if hc : c then a hc >>= k else b hc >>= k) by
    split <;> rfl]; exact h

theorem g_pure_bind {α β : Type} (x : α) {k : α → SailM β} (h : G Pre Is Iw E (k x)) :
    G Pre Is Iw E ((pure x : SailM α) >>= k) := by
  rwa [pure_bind]

/-! ### PSTATE read-modify-write (footprint = the changed fields) -/

theorem readPSTATE_run (s : State) : (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
theorem writePSTATE_run (x : ProcState) (s : State) :
    (writeReg Register.PSTATE x : SailM PUnit) s = .ok PUnit.unit {s with regs := Register.PSTATE.set x s.regs} := rfl

/-- Two consecutive `PSTATE` reads see the same value. -/
theorem g_readPSTATE_twice {β : Type} {K : ProcState → ProcState → SailM β}
    (h : G Pre Is Iw E (readReg Register.PSTATE >>= fun a => K a a)) :
    G Pre Is Iw E (readReg Register.PSTATE >>= fun a => readReg Register.PSTATE >>= fun b => K a b) :=
  fun s hs => h s hs

theorem g_rmwPSTATE_k {β : Type} {k : SailM β} (F : ProcState → ProcState) (L : Footprint)
    (hd : L.Pairwise Exception.Disj)
    (heq : ∀ rs, Register.PSTATE.set (F rs.PSTATE) rs =
      L.foldr (fun l acc => l.copy (Register.PSTATE.set (F rs.PSTATE) rs) acc) rs)
    (hfp : ∀ l ∈ L, l ∈ s3DataLocs) (hpre : ∀ s, Pre s → ExecW sX s) (hk : G (ExecW sX) Is Iw E k) :
    G Pre Is Iw E (readReg Register.PSTATE >>= fun w => writeReg Register.PSTATE (F w) >>= fun _ => k) :=
  fun s hs => by
    have hW := execW_set (fun _ rs => Register.PSTATE.set (F rs.PSTATE) rs) L hfp
      (fun _ => frames_of_copy_gen _ L hd heq) s (hpre s hs)
    exact hk _ hW

theorem g_rmwPSTATE {F : ProcState → ProcState} (L : Footprint)
    (hd : L.Pairwise Exception.Disj)
    (heq : ∀ rs, Register.PSTATE.set (F rs.PSTATE) rs =
      L.foldr (fun l acc => l.copy (Register.PSTATE.set (F rs.PSTATE) rs) acc) rs)
    (hfp : ∀ l ∈ L, l ∈ s3DataLocs) (hpre : ∀ s, Pre s → ExecW sX s) (hle : ∀ s, ExecW sX s → Is s) :
    G Pre Is Iw E (readReg Register.PSTATE >>= fun w => writeReg Register.PSTATE (F w)) :=
  fun s hs => hle _ (execW_set (fun _ rs => Register.PSTATE.set (F rs.PSTATE) rs) L hfp
      (fun _ => frames_of_copy_gen _ L hd heq) s (hpre s hs))

theorem el0_of_execW {s : State} (h : ExecW sX s) : s.regs.PSTATE.EL = 0#2 :=
  ((cycleExecReady_iff s).1 h.1).1.user.el0
theorem el0_of_execInvW {s : State} (h : ExecInvW W sX s) : s.regs.PSTATE.EL = 0#2 := el0_of_execW h.1.1

/-! ## Early-return blocks -/

theorem g_runSME {α : Type} {m : SailME α α} (hm : GE Pre Is Iw E m) : G Pre Is Iw E (SailME.run m) := fun s hs => by
  have h0 := hm s hs
  unfold SailME.run PreSail.PreSailME.run
  show RunOK2 Is Iw E (EStateM.bind (ExceptT.run m) _ s)
  simp only [EStateM.bind]
  generalize ExceptT.run m s = r at h0 ⊢
  rcases r with ⟨(e | e) | v, t⟩ | ⟨e, t⟩
  · cases e <;> exact h0
  · exact h0
  · exact h0
  · cases e <;> exact h0

theorem ge_bind {ε α β : Type} {x : SailME ε α} {f : α → SailME ε β} (hx : GE Pre Is Iw E x)
    (hf : ∀ a, GE Is Is' Iw E (f a)) (hle : ∀ s, Is s → Is' s) : GE Pre Is' Iw E (x >>= f) := fun s hs => by
  have h0 := hx s hs
  show RunOK2E Is' Iw E (EStateM.bind (ExceptT.run x) (ExceptT.bindCont f) s)
  simp only [EStateM.bind]
  generalize ExceptT.run x s = r at h0 ⊢
  rcases r with ⟨(e | e) | v, t⟩ | ⟨e, t⟩
  · cases e <;> exact h0
  · exact hle t h0
  · exact hf v t h0
  · cases e <;> exact h0

theorem ge_pure {ε α : Type} (a : α) (hle : ∀ s, Pre s → Is s) : GE Pre Is Iw E (pure a : SailME ε α) := hle

theorem ge_throwSME {ε α : Type} (e : ε) (hle : ∀ s, Pre s → Is s) : GE Pre Is Iw E (SailME.throw e : SailME ε α) :=
  hle

theorem ge_lift {ε α : Type} {x : SailM α} (hx : G Pre Is Iw E x) : GE Pre Is Iw E (ExceptT.lift x : SailME ε α) :=
  fun s hs => by
    have h0 := hx s hs
    show RunOK2E Is Iw E (EStateM.map Except.ok x s)
    simp only [EStateM.map]
    generalize x s = r at h0 ⊢
    rcases r with ⟨v, t⟩ | ⟨e, t⟩
    · exact h0
    · cases e <;> exact h0

theorem ge_monadLift {ε α : Type} {x : SailM α} (hx : G Pre Is Iw E x) : GE Pre Is Iw E (monadLift x : SailME ε α) :=
  ge_lift hx

theorem ge_ite {ε α : Type} (c : Prop) [Decidable c] {p q : SailME ε α} (hp : GE Pre Is Iw E p)
    (hq : GE Pre Is Iw E q) : GE Pre Is Iw E (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem ge_dite {ε α : Type} (c : Prop) [Decidable c] {p : c → SailME ε α} {q : ¬ c → SailME ε α}
    (hp : ∀ h, GE Pre Is Iw E (p h)) (hq : ∀ h, GE Pre Is Iw E (q h)) :
    GE Pre Is Iw E (if h : c then p h else q h) := by
  split
  · exact hp _
  · exact hq _

/-! ## Loops (the invariant is the mode's own `Is`) -/

theorem g_forInList {σ β : Type} (l : List σ) (b : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ a b, G Is Is Iw E (f a b)) (hle : ∀ s, Pre s → Is s) : G Pre Is Iw E (forIn l b f) := by
  refine g_pre hle ?_
  induction l generalizing b with
  | nil => exact g_pure _ (fun _ h => h)
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine g_bind (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact g_pure _ (fun _ h => h)
    | yield b' => exact ih b'

theorem g_natFix {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → SailM β) → SailM β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → SailM β), (∀ y hy, G Pre Is Iw E (rec y hy)) →
      G Pre Is Iw E (F x rec)) (x : α) :
    G Pre Is Iw E (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) := by
  suffices H : ∀ n x, h x < n → G Pre Is Iw E (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

theorem g_bind_same {α β : Type} {a : SailM α} {k : α → SailM β} (ha : G Pre Pre Iw E a)
    (hk : ∀ v, G Pre Is' Iw E (k v)) : G Pre Is' Iw E (a >>= k) := g_bind ha hk
theorem g_bind_post {α β : Type} {a : SailM α} {k : α → SailM β} (ha : G Pre Is Iw E a)
    (hk : ∀ v, G Is Is Iw E (k v)) : G Pre Is Iw E (a >>= k) := g_bind ha hk
theorem ge_bind_same {ε α β : Type} {x : SailME ε α} {f : α → SailME ε β} (hx : GE Pre Pre Iw E x)
    (hf : ∀ a, GE Pre Is' Iw E (f a)) (hle : ∀ s, Pre s → Is' s) : GE Pre Is' Iw E (x >>= f) := ge_bind hx hf hle
theorem ge_bind_post {ε α β : Type} {x : SailME ε α} {f : α → SailME ε β} (hx : GE Pre Is Iw E x)
    (hf : ∀ a, GE Is Is Iw E (f a)) : GE Pre Is Iw E (x >>= f) := ge_bind hx hf (fun _ h => h)

theorem g_ite_pos {α : Type} {c : Prop} [Decidable c] {p q : SailM α} (hc : c) (hp : G Pre Is Iw E p) :
    G Pre Is Iw E (if c then p else q) := by split <;> first | exact hp | contradiction
theorem g_ite_neg {α : Type} {c : Prop} [Decidable c] {p q : SailM α} (hc : ¬ c) (hq : G Pre Is Iw E q) :
    G Pre Is Iw E (if c then p else q) := by split <;> first | exact hq | contradiction
theorem ge_ite_pos {ε α : Type} {c : Prop} [Decidable c] {p q : SailME ε α} (hc : c) (hp : GE Pre Is Iw E p) :
    GE Pre Is Iw E (if c then p else q) := by split <;> first | exact hp | contradiction
theorem ge_ite_neg {ε α : Type} {c : Prop} [Decidable c] {p q : SailME ε α} (hc : ¬ c) (hq : GE Pre Is Iw E q) :
    GE Pre Is Iw E (if c then p else q) := by split <;> first | exact hq | contradiction
theorem ge_readPSTATE_bind {ε β : Type} {k : ProcState → SailME ε β} (hEL : ∀ s, Pre s → s.regs.PSTATE.EL = 0#2)
    (hk : ∀ v, v.EL = 0#2 → GE Pre Is Iw E (k v)) :
    GE Pre Is Iw E (monadLift (readReg Register.PSTATE : SailM ProcState) >>= k) :=
  fun s hs => hk _ (hEL s hs) s hs

end

/-! ## The generator -/

meta def pstateFieldsG : Array Lean.Name :=
  #[``PField.D, ``PField.A, ``PField.I, ``PField.F, ``PField.EXLOCK, ``PField.PAN, ``PField.UAO, ``PField.DIT,
    ``PField.TCO, ``PField.PM, ``PField.PPEND, ``PField.BTYPE, ``PField.ZA, ``PField.SM, ``PField.ALLINT,
    ``PField.SS, ``PField.IL, ``PField.EL, ``PField.nRW, ``PField.SP, ``PField.Q, ``PField.GE, ``PField.SSBS,
    ``PField.IT, ``PField.J, ``PField.T, ``PField.E, ``PField.M]

open Lean Meta in
meta def finLitG (n i : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some (mkApp (Lean.mkConst ``Fin) (mkRawNatLit n)), some (mkRawNatLit i), none]

open Lean Meta in
/-- The canonical locations written by a write to register reference `r` (as `#sum_gen`'s `regLocs`). -/
meta def regLocsG (r : Expr) : MetaM (Array Expr) := do
  let r ← whnfR (← instantiateMVars r)
  let some c := r.getAppFn.constName? | throwError "regLocs: register reference is not a constant: {r}"
  let args := r.getAppArgs
  if c == ``ArmFull.Regs.ref_gpr then
    let i := args[0]!
    let some k := (← whnf i).rawNatLit? | throwError "regLocs: non-literal GPR index {i}"
    return #[mkApp (Lean.mkConst ``Loc.gpr) (← mkAppOptM ``Fin.mk #[mkRawNatLit 31, mkRawNatLit k, args[1]!])]
  let s := c.getString!
  if c.getPrefix == ``ArmFull.Regs && s.startsWith "ref_" then
    let ty := (s.drop 4).toString
    let locC := Name.str ``Loc ("b" ++ ty)
    unless (← getEnv).contains locC do throwError "regLocs: no location constructor {locC} for {c}"
    return #[mkApp (Lean.mkConst locC) args[0]!]
  if c == ``ArmFull.Register.PSTATE then
    return #[Lean.mkConst ``Loc.nzcv] ++ pstateFieldsG.map fun f => mkApp (Lean.mkConst ``Loc.pstate) (Lean.mkConst f)
  if c == ``ArmFull.Register._Z then
    return ← (List.range 32).toArray.mapM fun i => return mkApp (Lean.mkConst ``Loc.z) (← finLitG 32 i)
  if c == ``ArmFull.Register._P then
    return ← (List.range 16).toArray.mapM fun i => return mkApp (Lean.mkConst ``Loc.p) (← finLitG 16 i)
  if c.getPrefix == `ArmFull.Register then
    let f := Name.str ``RField s
    if (← getEnv).contains f then return #[mkApp (Lean.mkConst ``Loc.field) (Lean.mkConst f)]
  throwError "regLocs: unknown register reference {c}"

meta def writeHeadsG : Lean.NameSet := Lean.NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg |>.insert ``ArmFull.writeReg

open Lean Elab Tactic Meta in
/-- Close goal `g` with `tac` completely, or throw. -/
meta def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
  let rest ← Tactic.run g (evalTactic tac)
  unless rest.isEmpty do throwError "side goal left"

set_option hygiene false in
/-- A write-set membership `∀ l ∈ L, l ∈ W` from the lemma's premise `hW : ∀ l ∈ U, l ∈ W`. -/
macro "sys_mem" : tactic => `(tactic| (intro l hl; apply hW; revert hl; revert l; decide +kernel))

open Lean Elab Tactic Meta in
set_option maxHeartbeats 1000000 in
/-- A register write `writeReg r x`: the mode's write rule at `r`'s canonical locations. In the strong mode the
membership `∀ l ∈ L, l ∈ W` is discharged from `hW` when present, else left open (harvested by the first pass). -/
elab "sys_wr" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``G do throwError "not a G goal"
  let args := t.getAppArgs
  let pre := args[0]!
  let is := args[1]!
  let p := args.back!
  let some h := p.getAppFn.constName? | throwError "no head"
  unless writeHeadsG.contains h do throwError "not a register write"
  let pa := p.getAppArgs
  let r := pa[pa.size - 2]!
  let x := pa[pa.size - 1]!
  let ls ← regLocsG r
  let L ← mkListLit (Lean.mkConst ``Loc) ls.toList
  if let some path ← IO.getEnv "SYS_GEN_WLOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s!"{(← ppExpr r).pretty}\t{if pre == is && pre.isAppOf ``ExecInvW then "S" else if pre.isAppOf ``ExecInvW then "T" else "W"}\t{((← ppExpr L).pretty).replace "\n" " "}"
  let rS ← Term.exprToSyntax r
  let xS ← Term.exprToSyntax x
  let LS ← Term.exprToSyntax L
  let tEq ← `(tactic| first
      | (intro rs; exact IsaWitness.Std.SummaryPhase0.Gen.gpr_copy_set _ _ _ rs)
      | (intro rs; exact IsaWitness.Std.SummaryPhase0.Gen.pstate_copy_set _ rs)
      | (intro rs; exact IsaWitness.Std.SummaryPhase0.Gen.p_copy_set _ rs)
      | (intro rs; exact IsaWitness.Std.SummaryPhase0.Gen.z_copy_set _ rs)
      | (intro _; rfl))
  let _ ← `(tactic| decide +kernel)
  let tFp ← `(tactic| (rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel))
  let tPw ← `(tactic| first | exact List.pairwise_singleton _ _ | (unfold Exception.Disj; decide +kernel))
  let old ← getGoals
  if pre == is && pre.isAppOf ``ExecInvW then
    evalTactic (← `(tactic| refine g_of_ps (ps_writeReg ?_ $rS $xS $LS (frames_of_copy $rS $xS $LS ?_ ?_) ?_ ?_ ?_)))
    let gs ← getGoals
    let [gWd, gPw, gEq, gMem, gFp, gHd] := gs.take 6 | throwError "sys_wr: unexpected goals"
    let step (nm : String) (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
      try closeWith g tac catch ex => throwError "sys_wr {nm}: {ex.toMessageData}"
    step "hWd" gWd (← `(tactic| assumption))
    step "pairwise" gPw tPw
    step "copy" gEq tEq
    step "data" gFp tFp
    step "entry" gHd (← `(tactic| (rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel)))
    let memOpen ← try closeWith gMem (← `(tactic| sys_mem)); pure false catch _ => pure true
    setGoals ((if memOpen then [gMem] else []) ++ gs.drop 6)
  else
    if pre.isAppOf ``ExecInvW then
      evalTactic (← `(tactic| refine g_of_pt (pt_writeReg $rS $xS $LS (frames_of_copy $rS $xS $LS ?_ ?_) ?_)))
    else
      evalTactic (← `(tactic| refine g_of_pw (pw_writeReg $rS $xS $LS (frames_of_copy $rS $xS $LS ?_ ?_) ?_)))
    let gs ← getGoals
    let [gPw, gEq, gFp] := gs.take 3 | throwError "sys_wr: unexpected goals"
    closeWith gPw tPw
    closeWith gEq tEq
    closeWith gFp tFp
    setGoals (gs.drop 3)
  let _ := old

open Lean Elab Tactic Meta in
/-- Succeeds iff every remaining goal is a write-set membership `∀ l ∈ L, l ∈ W` (harvested by the first pass). -/
elab "sys_only_mem" : tactic => do
  for g in ← getGoals do
    let ok ← g.withContext do
      forallTelescopeReducing (← instantiateMVars (← g.getType)) fun xs _ => do
        if xs.size != 2 then return false
        return (← instantiateMVars (← inferType xs[1]!)).isAppOf ``Membership.mem
    unless ok do throwError "goal left"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is in the terminal mode (`Pre` and `Is` differ). -/
elab "sys_is_t" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let args := t.getAppArgs
  unless args.size ≥ 2 && args[0]! != args[1]! do throwError "not terminal mode"

open Lean Elab Tactic Meta in
/-- Close a call `f args` with the generated lemma `pfx.f` (premises left as goals). -/
elab "g_known " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let p := p.consumeMData
  let some n := p.getAppFn.consumeMData.constName? | throwError "no head"
  let lem := `IsaWitness.Std.Cycle.Proof.SysGen ++ pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma {lem}"
  let c ← mkConstWithFreshMVarLevels lem
  let (ms, _, ty) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq ty t do throwError "lemma mismatch {lem}"
  g.assign (mkAppN c ms)
  let rest ← ms.filterM fun m => do return !(← m.mvarId!.isAssigned)
  replaceMainGoal (rest.toList.map (·.mvarId!))

/-- Callees the generator records open instead of descending into (exception entry, IMPLEMENTATION DEFINED). -/
meta def sysStopList : List Lean.Name :=
  [`ArmFull.Functions.AArch64_TakeException, `ArmFull.Functions.AArch64_TakeExceptionInDebugState,
   `ArmFull.Functions.AArch64_SystemAccessTrap, `ArmFull.Functions.AArch64_SystemAccessTrapSyndrome,
   `ArmFull.Functions.ExceptionSyndrome, `ArmFull.Functions.undefined_ExceptionRecord,
   `ArmFull.Functions.ImpDefBool, `ArmFull.Functions.__IMPDEF_boolean, `ArmFull.Functions.MaybeZeroSVEUppers]

/-- Stop-listed callees that are not inlined either (exception entry); IMPLEMENTATION DEFINED draws are still
inlined at a literal name, where the 144-way name test collapses to one configuration read of either value. -/
meta def sysNoInline : List Lean.Name :=
  [`ArmFull.Functions.AArch64_TakeException, `ArmFull.Functions.AArch64_TakeExceptionInDebugState,
   `ArmFull.Functions.AArch64_SystemAccessTrap, `ArmFull.Functions.AArch64_SystemAccessTrapSyndrome,
   `ArmFull.Functions.ExceptionSyndrome, `ArmFull.Functions.undefined_ExceptionRecord]

/-- Never generated as their own lemma, always inlined at the call: their only failure in isolation is an argument
assert (`X_set`/`X_read`: index `0..31`) that the caller's `ht` closes. -/
meta def sysAlwaysInline : List Lean.Name :=
  [`ArmFull.Functions.X_set, `ArmFull.Functions.X_read]

/-- Extra stop-list names from `SYS_GEN_STOP` (comma-separated, full names, e.g.
`ArmFull.Functions.Mem_read,ArmFull.Functions.AArch64_MemSingle_read__1`): recorded open, never descended into or
inlined. -/
meta def sysEnvStop : IO (List Lean.Name) := do
  let some v ← IO.getEnv "SYS_GEN_STOP" | return []
  return (v.splitOn ",").filterMap fun t =>
    let t := t.trimAscii.toString
    if t.isEmpty then none else some (t.toName)

open Lean Elab Tactic Meta in
/-- Inline a call of a small Sail function that has no generated lemma (its argument-dependent asserts then see
the caller's literal arguments). -/
elab "sys_inline" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let p := if p.getAppFn.constName? == some ``ExceptT.run then p.getAppArgs.back! else p
  let some n := p.getAppFn.constName? | throwError "no head constant"
  unless (`ArmFull.Functions).isPrefixOf n do throwError "head {n} is not a Sail function"
  if sysNoInline.contains n || (← sysEnvStop).contains n then throwError "{n} is never inlined (stop list)"
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no definition"
  let env ← getEnv
  unless env.contains (`IsaWitness.Std.Cycle.Proof.SysGen ++ `failS ++ n) ||
      env.contains (`IsaWitness.Std.Cycle.Proof.SysGen ++ `failW ++ n) do
    throwError "{n} not yet attempted"
  let cap := 1500
  let closedArgs := p.getAppArgs.all fun a => !a.hasFVar && !a.hasMVar
  if !closedArgs && IsaWitness.Std.Kit.Closure.sizeUpTo cap d.value ≥ cap then
    throwError "{n} too large to inline"
  evalTactic (← `(tactic| unfold $(mkIdent n):ident))

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is an `ite`/`dite` whose condition is closed (decidable by simprocs). -/
elab "sys_ite_closed" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let p := if p.getAppFn.constName? == some ``ExceptT.run then p.getAppArgs.back! else p
  unless p.isAppOfArity ``ite 5 || p.isAppOfArity ``dite 5 do throwError "not an if"
  let c := p.getArg! 1
  if c.hasFVar || c.hasMVar then throwError "open condition"

open Lean Elab Tactic Meta in
/-- Fails iff the goal's program is a call of a Sail function not yet attempted (demand-driven: the driver
generates it first instead of the step unfolding it). -/
elab "sys_not_blocked" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G || t.isAppOf ``GE do return
  let some p := t.getAppArgs.back? | return
  let p := if p.getAppFn.constName? == some ``ExceptT.run then p.getAppArgs.back! else p
  let some n := p.getAppFn.constName? | return
  unless (`ArmFull.Functions).isPrefixOf n do return
  if (match n with | .str _ s => s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" | _ => true) then return
  let env ← getEnv
  let ns := `IsaWitness.Std.Cycle.Proof.SysGen
  let known := [`okS, `okT, `okW, `failS, `failW].any fun k => env.contains (ns ++ k ++ n)
  unless known do throwError "blocked on {n}"

open Lean Elab Tactic Meta in
/-- Close an exception-level premise of a seed lemma (`el = EL0`, `el ≠ EL0`), from literals or the EL0 fact. -/
elab "sys_el_eq" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let isEL (e : Expr) := e.isAppOfArity ``Eq 3 && (e.getArg! 0).isAppOfArity ``BitVec 1
  let ok := isEL t || (t.isAppOfArity ``Not 1 && isEL (t.getArg! 0)) || (t.isAppOfArity ``Ne 3)
  unless ok do throwError "not an EL premise"
  evalTactic (← `(tactic| first
    | decide
    | (simp only [EL0, EL1, EL2, EL3]; done)
    | (simp only [EL0, EL1, EL2, EL3] at *; assumption)
    | (simp only [EL0, EL1, EL2, EL3] at *; simp_all; done)))

open Lean Elab Tactic Meta in
/-- Substitute a small join point / `let` at the head of a program (so the values flowing into it stay known),
instead of abstracting it (`ev_jp`). -/
elab "sys_zeta" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G || t.isAppOf ``GE do throwError "not G"
  let p := t.getAppArgs.back!
  let (p, wrap) := if p.getAppFn.constName? == some ``ExceptT.run then
      (p.getAppArgs.back!, fun (q : Expr) => mkAppN p.getAppFn (p.getAppArgs.set! (p.getAppNumArgs - 1) q))
    else (p, id)
  let .letE _ _ v b _ := p.consumeMData | throwError "no let at the head"
  if IsaWitness.Std.Kit.Closure.sizeUpTo 3000 v ≥ 3000 then throwError "join point too large"
  let t' := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppNumArgs - 1) (wrap (b.instantiate1 v)))
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq t']

open Lean Meta in
/-- The PSTATE locations `F w` changes, for a fresh `w` (a field is unchanged when it is literally `w.field`). -/
meta def pstateChanged (F : Expr) : MetaM (Option (List Expr)) := do
  withLocalDeclD `w (mkConst ``ArmFull.ProcState) fun w => do
    let e ← whnfR (← instantiateMVars (F.beta #[w]))
    let e ← whnfCore e
    unless e.isAppOfArity ``ArmFull.ProcState.mk 32 do return none
    let names := #["N","Z","C","V","D","A","I","F","EXLOCK","PAN","UAO","DIT","TCO","PM","PPEND","BTYPE","ZA","SM",
      "ALLINT","SS","IL","EL","nRW","SP","Q","GE","SSBS","IT","J","T","E","M"]
    let mut out : Array Expr := #[]
    let mut nzcv := false
    for i in [0:32] do
      let a := e.getArg! i
      let fld := Name.mkStr ``ArmFull.ProcState names[i]!
      let same := (a.isAppOfArity fld 1 && a.appArg! == w) || (a.isProj && a.projIdx! == i && a.projExpr! == w)
      unless same do
        if i < 4 then nzcv := true
        else out := out.push (mkApp (mkConst ``IsaWitness.Std.Loc.pstate) (mkConst (Name.mkStr ``IsaWitness.Std.PField names[i]!)))
    if nzcv then out := #[mkConst ``IsaWitness.Std.Loc.nzcv] ++ out
    return some out.toList

open Lean Elab Tactic Meta in
/-- `readReg PSTATE >>= fun w => (readReg PSTATE >>= …)` collapses; `readReg PSTATE >>= fun w => writeReg PSTATE (F w)
[>>= k]` closes by `execW_set` with the changed fields as footprint (terminal / weak modes). -/
elab "sys_rmw" : tactic => withMainContext do
  let isOp (e : Expr) (op : String) : Bool :=
    match e.getAppFn.constName? with
    | some (.str _ s) => s == op && (e.getAppArgs.back?.map (·.consumeMData.isConstOf ``ArmFull.Register.PSTATE)).getD false
    | _ => false
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``G do throwError "not G"
  let p := t.getAppArgs.back!.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let m := (p.getArg! 4).consumeMData
  unless isOp m "readReg" do throwError "not a PSTATE read"
  let .lam _ _ body _ := (p.getArg! 5).consumeMData | throwError "no binder"
  let body := body.consumeMData
  -- second read
  if body.isAppOfArity ``Bind.bind 6 then
    let m2 := (body.getArg! 4).consumeMData
    if isOp m2 "readReg" then
      evalTactic (← `(tactic| refine g_readPSTATE_twice ?_)); return
  -- the write (with or without a continuation)
  let (wr, hasK) := if body.isAppOfArity ``Bind.bind 6 then ((body.getArg! 4).consumeMData, true) else (body, false)
  let wrOk := match wr.getAppFn.constName? with
    | some (.str _ s) => s == "writeReg" && wr.getAppNumArgs ≥ 2 &&
        (wr.getArg! (wr.getAppNumArgs - 2)).consumeMData.isConstOf ``ArmFull.Register.PSTATE
    | _ => false
  unless wrOk do throwError "not a PSTATE write"
  let x := wr.getAppArgs.back!
  if x.hasLooseBVars then
    let F := Expr.lam `w (mkConst ``ArmFull.ProcState) x .default
    let some L ← pstateChanged F | throwError "PSTATE value is not a record update"
    let Ls ← Lean.Elab.Term.exprToSyntax (← mkListLit (mkConst ``IsaWitness.Std.Loc) L)
    -- `sX` from the weak invariant argument `ExecW sX`
    let iw := (t.getArg! 2).consumeMData
    unless iw.isAppOf ``ExecW do throwError "Iw is not ExecW"
    let sXs ← Lean.Elab.Term.exprToSyntax iw.appArg!
    let tac ← if hasK then `(tactic| refine g_rmwPSTATE_k (sX := $sXs) _ $Ls ?_ ?_ ?_ ?_ ?_)
      else `(tactic| refine g_rmwPSTATE (sX := $sXs) $Ls ?_ ?_ ?_ ?_ ?_)
    evalTactic tac
    let gs ← getGoals
    -- hd, heq, hfp, hpre, (hk | hle)
    let closeT : List (TSyntax `tactic) := [
      ← `(tactic| first | exact List.pairwise_singleton _ _ | exact List.Pairwise.nil | (unfold Exception.Disj; decide +kernel)),
      ← `(tactic| (intro rs; simp only [List.foldr, Loc.copy, ArmFull.Register.PSTATE, PField.set, PField.get])),
      ← `(tactic| (rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)),
      ← `(tactic| first | exact fun _ h => h.1.1 | exact fun _ h => h)]
    let mut rest : List MVarId := []
    for (gi, i) in gs.zipIdx do
      if i < 4 then
        let r ← Lean.Elab.Tactic.run gi (evalTactic closeT[i]!)
        unless r.isEmpty do throwError "sys_rmw: side goal {i} open"
      else if i == 4 && !hasK then
        let r ← Lean.Elab.Tactic.run gi (evalTactic (← `(tactic| exact fun _ h => h)))
        unless r.isEmpty do throwError "sys_rmw: Is is not ExecW"
      else rest := rest ++ [gi]
    setGoals rest
  else throwError "write does not depend on the read"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is syntactically a `bind` (so bind rules never match through `whnf`). -/
elab "sys_is_bind" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let p := (if p.getAppFn.constName? == some ``ExceptT.run then p.getAppArgs.back! else p).consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is syntactically `n .. >>= k` (no unfolding). -/
elab "sys_phead " n:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G || t.isAppOf ``GE do throwError "not a program property"
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  let p := if p.isAppOf ``ExceptT.run then p.getAppArgs.back!.consumeMData else p
  let some c := p.getAppFn.consumeMData.constName? | throwError "no head constant"
  let ns ← realizeGlobalConstNoOverload n
  unless c == ns do throwError "head {c} is not {ns}"

open Lean Elab Tactic Meta in
elab "sys_bind_head " n:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let some c := (p.getArg! 4).consumeMData.getAppFn.consumeMData.constName? | throwError "no head"
  let ns ← realizeGlobalConstNoOverload n
  unless c == ns do throwError "head {c} is not {ns}"

set_option hygiene false in
/-- Path fact: the tested `EL2Enabled()` value, as `el2At sX.regs = b` (`S3SysQB.g_bind_el2Enabled`). A branch
contradicting an earlier tested value closes. -/
macro "sys_el2_bind" : tactic => `(tactic|
  (sys_bind_head ArmFull.Functions.EL2Enabled
   refine g_bind_el2Enabled (fun b hb => ?_)
   cases b
   all_goals try (exfalso; exact Bool.noConfusion ((show SimdAccess.el2At _ = true by assumption).symm.trans (show SimdAccess.el2At _ = false by assumption)))))

open Lean Elab Tactic Meta in
/-- Head normalisation of a `G` goal `(m >>= k)` whose first action is itself a bind / `if` / `pure`
(syntactic check, so no call is unfolded). -/
elab "sys_norm" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G do throwError "not G"
  let p := t.getAppArgs.back!
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let m := (p.getArg! 4).consumeMData
  if m.isAppOfArity ``Bind.bind 6 then evalTactic (← `(tactic| refine g_bind_assoc ?_))
  else if m.isAppOfArity ``ite 5 then evalTactic (← `(tactic| refine g_ite_bind _ ?_))
  else if m.isAppOfArity ``dite 5 then evalTactic (← `(tactic| refine g_dite_bind _ ?_))
  else if m.isAppOfArity ``Pure.pure 4 then evalTactic (← `(tactic| refine g_pure_bind _ ?_))
  else if m.getAppFn.isLambda then
    let p' := mkAppN p.getAppFn (p.getAppArgs.set! 4 m.headBeta)
    let t' := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppNumArgs - 1) p')
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq t']
  else if let .letE n ty v b nd := m then
    -- `(let x := v; b) >>= k` ≡ `let x := v; b >>= k` (definitional; `k` is closed under the binder)
    let args := p.getAppArgs
    let k := args[5]!
    let inner := mkAppN p.getAppFn (args.set! 4 b |>.set! 5 (k.liftLooseBVars 0 1))
    let p' := Expr.letE n ty v inner nd
    let t' := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppNumArgs - 1) p')
    let g ← getMainGoal
    replaceMainGoal [← g.replaceTargetDefEq t']
  else throwError "head already normal"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is a program property (`G`/`GE`). -/
elab "sys_side_not" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G || t.isAppOf ``GE do throwError "not a program property"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is not a program property (`G`/`GE`): `exact`/`assumption` against a program property
would unify through the program's definition. -/
elab "sys_side" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.isAppOf ``G || t.isAppOf ``GE then throwError "program goal"

macro "sys_le" : tactic => `(tactic| (sys_side; first | exact fun _ h => h | exact fun _ h => le_execW h))
macro "sys_el0" : tactic => `(tactic| first | exact fun _ h => el0_of_execInvW h | exact fun _ h => el0_of_execW h)

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal has no free variables (so `decide` cannot get stuck unfolding a variable). -/
elab "sys_closed" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.hasFVar || t.hasMVar then throwError "open goal"

set_option hygiene false in
macro "sys_cond" : tactic => `(tactic| focus first
  | (sys_closed; decide)
  | (simp only [hEL, EL0, EL1, EL2, EL3]; done)
  | (simp only [hEL, EL0, EL1, EL2, EL3]; sys_closed; decide)
  | (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done)
  | (simp only [*, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false, beq_self_eq_true]; done)
  | (simp only [*]; sys_closed; decide)
  | (simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt]; omega))

open Lean Elab Tactic Meta in
/-- Reduce a matcher application at the head of the program (a `match` on a constructor, after instantiation) by
`whnfCore` (iota/beta only, no delta), so the syntactic rules (`sys_rmw`, bind rules) see the arm itself rather than
matching it up to definitional unfolding. -/
elab "sys_match_reduce" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``G do throwError "not G"
  let p := t.getAppArgs.back!.consumeMData
  let some fn := p.getAppFn.constName? | throwError "no const head"
  unless (← Meta.isMatcher fn) do throwError "not a matcher"
  let p' ← Meta.whnfCore p
  if p' == p then throwError "matcher does not reduce"
  let args := t.getAppArgs
  let t' := mkAppN t.getAppFn (args.set! (args.size - 1) p')
  replaceMainGoal [← g.replaceTargetDefEq t']

set_option hygiene false in
/-- Side goals of `ps_systemAccessTrap`: the class literal (`decide`), the EL1 target (`Or.inl rfl`), and an EL2
target from a tested `EL2Enabled()` in context (`sys_el2_bind`); otherwise left open (recorded by the driver). -/
macro "sys_trap_side" : tactic => `(tactic| first | decide | exact (fun _ _ => Or.inl rfl) | exact (fun _ hu => Or.inr ⟨rfl, (el2Enabled_fst_eq_start hu).trans (by assumption)⟩) | skip)

/-- Record/replay state for `sys_firstp` (pass 1 records the winning alternative per call, pre-order; pass 2
replays it). Mode 0 off, 1 record, 2 replay. -/
meta initialize sysRecRef : IO.Ref (Array Nat) ← IO.mkRef #[]
meta initialize sysModeRef : IO.Ref Nat ← IO.mkRef 0
meta initialize sysCurRef : IO.Ref Nat ← IO.mkRef 0
meta initialize sysDivRef : IO.Ref Nat ← IO.mkRef 0
meta initialize sysIteCache : IO.Ref (Option (Lean.MVarId × Bool)) ← IO.mkRef none

open Lean Elab Tactic in
/-- `first` with record/replay and optional per-alternative timing (`SYS_GEN_PROF`). Same backtracking semantics as
`first` (each alternative runs `withoutRecover`). -/
syntax (name := sysFirstP) "sys_firstp " withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic

open Lean Elab Tactic in
@[tactic sysFirstP] public meta def evalSysFirstP : Tactic := fun stx => do
  let alts := stx[1].getArgs.map (·[1])
  let prof ← IO.getEnv "SYS_GEN_PROF"
  let mode ← (sysModeRef.get : IO Nat)
  let runAlt (i : Nat) : TacticM Bool := do
    let s ← saveState
    let t0 ← IO.monoNanosNow
    let ok ← try (do withoutRecover (evalTactic alts[i]!); pure true) catch _ => (do s.restore; pure false)
    if let some path := prof then
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn s!"{i}\t{if ok then 1 else 0}\t{((← IO.monoNanosNow) - t0) / 1000}"
    return ok
  if mode == 2 then
    let cur ← (sysCurRef.get : IO Nat)
    let rec_ ← (sysRecRef.get : IO (Array Nat))
    if h : cur < rec_.size then
      let k := rec_[cur]
      sysCurRef.set (cur + 1)
      if k < alts.size then
        if ← runAlt k then return
      else if k == 9999 then
        for i in [0:min 4 alts.size] do
          if ← runAlt i then return
        throwError "sys_firstp: no alternative applies"
    -- divergence: full search for the rest of this pass
    sysDivRef.modify (· + 1)
    sysModeRef.set 0
    for i in [0:alts.size] do
      if ← runAlt i then return
    throwError "sys_firstp: no alternative applies"
  else if mode == 1 then
    let slot := (← (sysRecRef.get : IO (Array Nat))).size
    sysRecRef.modify (·.push 9998)
    let body : TacticM Unit := do
      for i in [0:alts.size] do
        let sz := (← (sysRecRef.get : IO (Array Nat))).size
        if ← runAlt i then
          sysRecRef.modify (·.set! slot i)
          return
        sysRecRef.modify (·.shrink sz)
      sysRecRef.modify (·.set! slot 9999)
      throwError "sys_firstp: no alternative applies"
    tryCatchRuntimeEx body (fun ex => do
      sysRecRef.modify (fun a => (a.shrink (slot + 1)).set! slot 9998)
      throw ex)
  else
    for i in [0:alts.size] do
      if ← runAlt i then return
    throwError "sys_firstp: no alternative applies"

open Lean Elab Tactic Meta in
/-- Head pre-filter for a `refine`/`exact` alternative of `sys_step`: fails only when the term's conclusion program
certainly cannot unify with the goal's (a `bind`/`ite`/`dite` head against a different head, or two binds whose first
actions are different constant calls, or `G` against `GE`). Unclear cases (elaboration error, non-constant heads)
pass, so the alternative then runs exactly as before. -/
elab "sys_fits " e:term : tactic => withMainContext do
  let dbg ← IO.getEnv "SYS_GEN_FITDBG"
  let say (m : String) : TacticM Unit := do
    if let some p := dbg then
      let h ← IO.FS.Handle.mk p .append
      h.putStrLn m
  let gt ← instantiateMVars (← (← getMainGoal).getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do
    say s!"goal-notG {gt.getAppFn}"
    return
  let lt? ← withoutModifyingState <| observing? do
    let v ← Term.withoutErrToSorry <| Term.elabTerm e none true
    let ty ← instantiateMVars (← inferType v)
    let (_, _, b) ← forallMetaTelescope ty
    instantiateMVars b
  let some lt := lt? | do
    say s!"elabfail {e}"
    return
  unless lt.isAppOf ``G || lt.isAppOf ``GE do
    say s!"lemma-notG {lt.getAppFn}"
    return
  if lt.isAppOf ``G != gt.isAppOf ``G then throwError "G/GE mismatch"
  let some gp := gt.getAppArgs.back? | return
  let some lp := lt.getAppArgs.back? | return
  let gp := gp.consumeMData; let lp := lp.consumeMData
  let rigid : List Name := [``Bind.bind, ``ite, ``dite]
  let hd (x : Expr) : Option Name := x.getAppFn.consumeMData.constName?
  match hd gp, hd lp with
  | some a, some b =>
    if a != b && (rigid.contains a || rigid.contains b) then throwError "head {a} vs {b}"
    if a != b && (a.getPrefix == `ArmFull.Functions || b.getPrefix == `ArmFull.Functions) then
      throwError "call head {a} vs {b}"
    if a == ``Bind.bind && b == ``Bind.bind && gp.getAppNumArgs == 6 && lp.getAppNumArgs == 6 then
      let strip (x : Expr) : Expr := Id.run do
        let mut y := x.consumeMData
        for _ in [0:4] do
          if y.isAppOf ``liftM || y.isAppOf ``monadLift || y.isAppOf ``MonadLift.monadLift || y.isAppOf ``ExceptT.lift then
            y := (y.getAppArgs.back!).consumeMData
        return y
      match hd (strip (gp.getArg! 4)), hd (strip (lp.getArg! 4)) with
      | some c, some d => if c != d then throwError "first action {c} vs {d}"
      | _, _ => pure ()
  | _, _ => say s!"nohead {gp.getAppFn} / {lp.getAppFn}"


open Lean Elab Tactic Meta in
/-- Syntactic pre-filter (no elaboration): fails only when the goal's program is a `bind` whose first action (through
lift wrappers) is a call of a constant other than `n`. -/
elab "sys_first_is " n:ident : tactic => withMainContext do
  let gt ← instantiateMVars (← (← getMainGoal).getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do return
  let some gp := gt.getAppArgs.back? | return
  let gp := gp.consumeMData
  unless gp.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let mut y := (gp.getArg! 4).consumeMData
  for _ in [0:4] do
    if y.isAppOf ``liftM || y.isAppOf ``monadLift || y.isAppOf ``MonadLift.monadLift || y.isAppOf ``ExceptT.lift then
      y := (y.getAppArgs.back!).consumeMData
  let some c := y.getAppFn.consumeMData.constName? | return
  let ns ← realizeGlobalConstNoOverload n
  if c != ns then throwError "first action {c} is not {ns}"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is a terminal-mode `G` of a bind whose head callee has a terminal summary `okT` and no
strong one (decision 106a: `EffectiveMDSELR_EL1_BANK` mid-body); the strong split would strand it. -/
elab "sys_bind_t" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``G do throwError "not G"
  let args := t.getAppArgs
  unless args.size ≥ 2 && args[0]! != args[1]! do throwError "not terminal mode"
  let p := args.back!.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let some n := (p.getArg! 4).consumeMData.getAppFn.consumeMData.constName? | throwError "no head"
  let env ← getEnv
  let ns := `IsaWitness.Std.Cycle.Proof.SysGen
  unless env.contains (ns ++ `okT ++ n) && !env.contains (ns ++ `okS ++ n) do throwError "no okT-only lemma"

open Lean Elab Tactic Meta in
/-- Pre-filter for `g_known`: fails unless the program's head constant already has a `pfx` lemma (or marker). -/
elab "sys_has_lemma " pfx:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  let some n := p.consumeMData.getAppFn.consumeMData.constName? | throwError "no head"
  unless (← getEnv).contains (`IsaWitness.Std.Cycle.Proof.SysGen ++ pfx.getId.eraseMacroScopes ++ n) do
    throwError "no lemma"

open Lean Elab Tactic Meta in
meta def sysIteMaybe (g : MVarId) : TacticM Bool := g.withContext do
  let gt ← instantiateMVars (← g.getType)
  unless gt.isAppOf ``G || gt.isAppOf ``GE do return true
  let some p := gt.getAppArgs.back? | return true
  let p := p.consumeMData
  unless p.isAppOfArity ``ite 5 do return true
  let c := p.getArg! 1
  let fvs := (collectFVars {} c).fvarIds
  if fvs.isEmpty then return true
  let lctx ← getLCtx
  -- Prop hypotheses (the only things simp [*] / omega / assumption can use about a variable)
  let mut props : Array (FVarId × Expr) := #[]
  for d in lctx do
    unless d.isImplementationDetail || d.isLet do
      if ← Meta.isProp d.type then props := props.push (d.fvarId, d.type)
  -- a variable is constrained iff a Prop hypothesis mentions it; a let variable iff all variables of its value are
  let mut free := false
  let mut work := fvs.toList
  let mut seen : Std.HashSet FVarId := {}
  while !work.isEmpty do
    let fv := work.head!
    work := work.tail!
    if seen.contains fv then continue
    seen := seen.insert fv
    if props.any (fun (i, ty) => i != fv && ty.containsFVar fv) then continue
    match lctx.find? fv with
    | some d =>
      if let some v := d.value? then
        work := work ++ (collectFVars {} v).fvarIds.toList
      else if !(← Meta.isProp d.type) then free := true
    | none => pure ()
  unless free do return true
  let boolT ← `(tactic| (simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or,
      Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true, not_true_eq_false, Bool.not_eq_true, Bool.not_eq_false]; done))
  for goalTy in [c, mkNot c] do
    let decided ← withoutModifyingState do
      let m ← mkFreshExprMVar goalTy
      try
        let rest ← Lean.Elab.Tactic.run m.mvarId! (Lean.Elab.Tactic.evalTactic boolT)
        pure rest.isEmpty
      catch _ => pure false
    if decided then return true
  return false

open Lean Elab Tactic Meta in
/-- Pre-filter for the decided-`ite` rules: fails (skip them) when the condition mentions a variable no hypothesis
mentions and Bool normalization alone does not decide it; then no hypothesis-based simp, `decide` or `omega` in
`sys_cond` can decide it either. Unclear cases pass. -/
elab "sys_ite_maybe" : tactic => withMainContext do
  let g ← getMainGoal
  if let some (g', ok) ← (sysIteCache.get : IO (Option (MVarId × Bool))) then
    if g' == g then
      unless ok do throwError "condition not decidable here (cached)"
      return
  let ok ← sysIteMaybe g
  sysIteCache.set (some (g, ok))
  unless ok do throwError "condition not decidable here"


/-- One head-directed step of the sys closure proof. -/
syntax "sys_step" : tactic
set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| sys_not_blocked; sys_firstp
  | sys_le
  | (sys_side; assumption)
  | (sys_side; sys_mem)
  | (sys_side; sys_el_eq)
  | ev_beta
  | sys_zeta
  | ev_jp
  | ev_hyp
  | sys_match_reduce
  | (ev_head Pure.pure; refine g_pure _ ?_)
  | (sys_fits (ge_pure _ ?_); refine ge_pure _ ?_)
  | (sys_fits (ge_throwSME _ ?_); refine ge_throwSME _ ?_)
  | (sys_first_is HaveEL; refine g_haveEL3_bind ?_ ?_; first | exact fun _ h => haveEL3_of_execInvW h | exact fun _ h => haveEL3_of_execW h)
  | sys_rmw
  | sys_norm
  | (sys_ite_closed; simp only [String.reduceBEq, String.reduceEq, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])
  | (sys_first_is HaveRME; refine g_const_bind (m := HaveRME ()) false ?_ ?_; first | exact fun _ h => cHaveRME h.1.1 | exact fun _ h => cHaveRME h)
  | (sys_first_is HaveRME; refine ge_const_bind (m := HaveRME ()) false ?_ ?_; first | exact fun _ h => cHaveRME h.1.1 | exact fun _ h => cHaveRME h)
  | (sys_first_is HaveAArch64; refine g_const_bind (m := HaveAArch64 ()) true ?_ ?_; first | exact fun _ h => cHaveAArch64 h.1.1 | exact fun _ h => cHaveAArch64 h)
  | (sys_first_is HaveAArch64; refine ge_const_bind (m := HaveAArch64 ()) true ?_ ?_; first | exact fun _ h => cHaveAArch64 h.1.1 | exact fun _ h => cHaveAArch64 h)
  | (sys_first_is HaveEL; refine g_const_bind (m := HaveEL EL3) true ?_ ?_; first | exact fun _ h => cHaveEL3 h.1.1 | exact fun _ h => cHaveEL3 h)
  | (sys_first_is HaveEL; refine ge_const_bind (m := HaveEL EL3) true ?_ ?_; first | exact fun _ h => cHaveEL3 h.1.1 | exact fun _ h => cHaveEL3 h)
  | (sys_first_is UsingAArch32; refine g_const_bind (m := UsingAArch32 ()) false ?_ ?_; first | exact fun _ h => cUsingAArch32 h.1.1 | exact fun _ h => cUsingAArch32 h)
  | (sys_first_is UsingAArch32; refine ge_const_bind (m := UsingAArch32 ()) false ?_ ?_; first | exact fun _ h => cUsingAArch32 h.1.1 | exact fun _ h => cUsingAArch32 h)
  | (sys_first_is HaveTME; refine g_const_bind (m := HaveTME ()) false ?_ ?_; first | exact fun _ h => cHaveTME h.1.1 | exact fun _ h => cHaveTME h)
  | (sys_first_is HaveTME; refine ge_const_bind (m := HaveTME ()) false ?_ ?_; first | exact fun _ h => cHaveTME h.1.1 | exact fun _ h => cHaveTME h)
  | g_known okS
  | g_known okT
  | (sys_has_lemma okS; refine g_post (fun _ h => le_execW h) ?_; g_known okS)
  | (sys_has_lemma okW; refine g_pre (fun _ h => le_execW h) ?_; g_known okW)
  | g_known okW
  | sys_wr
  | (sys_fits (g_readPSTATE_bind ?_ (fun _ hEL => ?_)); refine g_readPSTATE_bind ?_ (fun _ hEL => ?_); sys_el0)
  | (sys_fits (ge_readPSTATE_bind ?_ (fun _ hEL => ?_)); refine ge_readPSTATE_bind ?_ (fun _ hEL => ?_); sys_el0)
  | (sys_fits (g_readPMUSERENR_bind hP (fun _ hEN hCR hER hUEN hIR => ?_)); refine g_readPMUSERENR_bind hP (fun _ hEN hCR hER hUEN hIR => ?_))
  | (sys_fits (g_of_ps ps_el2Enabled); exact g_of_ps ps_el2Enabled)
  | (sys_fits (g_of_pt (pt_of_ps ps_el2Enabled)); exact g_of_pt (pt_of_ps ps_el2Enabled))
  | (sys_fits (g_readMDSCR_bind hS (fun _ hEnSPM => ?_)); refine g_readMDSCR_bind hS (fun _ hEnSPM => ?_))
  | (sys_first_is Halted; refine g_halted_bind ?_)
  | (sys_fits (g_of_ps ps_halted); exact g_of_ps ps_halted)
  | (sys_fits (g_of_pt (pt_of_ps ps_halted)); exact g_of_pt (pt_of_ps ps_halted))
  | (sys_fits (g_of_ps ps_edscrRead); exact g_of_ps ps_edscrRead)
  | (sys_fits (g_of_pt (pt_of_ps ps_edscrRead)); exact g_of_pt (pt_of_ps ps_edscrRead))
  | (sys_first_is IsFeatureImplemented; refine g_bind_feature ?_)
  | (sys_fits (g_of_ps (ps_readReg _)); exact g_of_ps (ps_readReg _)) | (sys_fits (g_of_pt (pt_readReg _)); exact g_of_pt (pt_readReg _)) | (sys_fits (g_of_pw (pw_readReg _)); exact g_of_pw (pw_readReg _))
  | (sys_fits (g_of_ps (ps_occLabel _)); exact g_of_ps (ps_occLabel _)) | (sys_fits (g_of_pt (pt_occLabel _)); exact g_of_pt (pt_occLabel _)) | (sys_fits (g_of_pw (pw_occLabel _)); exact g_of_pw (pw_occLabel _))
  | (sys_fits (g_of_ps (ps_chooseAt _ _)); exact g_of_ps (ps_chooseAt _ _)) | (sys_fits (g_of_pt (pt_chooseAt _ _)); exact g_of_pt (pt_chooseAt _ _)) | (sys_fits (g_of_pw (pw_chooseAt _ _)); exact g_of_pw (pw_chooseAt _ _))
  | (sys_fits (g_of_ps (ps_choose _)); exact g_of_ps (ps_choose _)) | (sys_fits (g_of_pt (pt_choose _)); exact g_of_pt (pt_choose _)) | (sys_fits (g_of_pw (pw_choose _)); exact g_of_pw (pw_choose _))
  | (sys_fits (g_of_ps (ps_logEvent _)); exact g_of_ps (ps_logEvent _)) | (sys_fits (g_of_pt (pt_logEvent _)); exact g_of_pt (pt_logEvent _)) | (sys_fits (g_of_pw (pw_logEvent _)); exact g_of_pw (pw_logEvent _))
  | (sys_fits (g_of_ps (ps_assert _ _ ?_)); refine g_of_ps (ps_assert _ _ ?_); sys_cond) | (sys_fits (g_of_pt (pt_assert _ _ ?_)); refine g_of_pt (pt_assert _ _ ?_); sys_cond)
  | (sys_fits (g_of_pw (pw_assert _ _ ?_)); refine g_of_pw (pw_assert _ _ ?_); sys_cond)
  | (sys_fits (g_of_ps (ps_throw _ ?_)); refine g_of_ps (ps_throw _ ?_); decide) | (sys_fits (g_of_pt (pt_throw _ ?_)); refine g_of_pt (pt_throw _ ?_); decide)
  | (sys_fits (g_of_pw (pw_throw _ ?_)); refine g_of_pw (pw_throw _ ?_); decide)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_ps (ps_el3SysTrap hT _ ?_); decide)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_el3SysTrap hT _ ?_)); decide)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_ps (ps_systemAccessTrap hFp ha64 _ _ ?_ ?_); decide; sys_trap_side)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_systemAccessTrap hFp ha64 _ _ ?_ ?_)); decide; sys_trap_side)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_ps (ps_systemAccessTrap128 hFp ha64 _ ?_) <;> sys_trap_side)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_systemAccessTrap128 hFp ha64 _ ?_)) <;> sys_trap_side)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_ps (ps_systemAccessTrap hFp ha64 _ _ ?_ ?_) <;> sys_trap_side)
  | (ev_head AArch64_SystemAccessTrap; refine g_of_pt (pt_of_ps (ps_systemAccessTrap hFp ha64 _ _ ?_ ?_)) <;> sys_trap_side)
  | (ev_head PreSail.internal_pick_at; unfold PreSail.internal_pick_at)
  | (ev_head ArmFull.SailME.run; refine g_runSME ?_)
  | (sys_fits (ge_monadLift ?_); refine ge_monadLift ?_)
  | (sys_fits (ge_lift ?_); refine ge_lift ?_)
  | (sys_is_bind; refine ge_bind_same ?_ (fun _ => ?_) ?_; focus (repeat' sys_step; sys_only_mem))
  | (sys_is_bind; sys_is_t; refine ge_bind_post ?_ (fun _ => ?_))
  | (sys_first_is IsHighestEL; (try rw [hEL]); refine g_isHighestEL0_bind ?_)
  | sys_el2_bind
  | (sys_bind_t; refine g_bind_post ?_ (fun _ => ?_); g_known okT)
  | (sys_is_bind; refine g_bind_same ?_ (fun _ => ?_); focus (repeat' sys_step; sys_only_mem))
  | (sys_is_bind; sys_is_t; refine g_bind_post ?_ (fun _ => ?_))
  | (sys_fits (g_map _ ?_); refine g_map _ ?_)
  | (sys_ite_maybe; sys_fits (g_ite_pos ?_ ?_); refine g_ite_pos ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (g_ite_neg ?_ ?_); refine g_ite_neg ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (ge_ite_pos ?_ ?_); refine ge_ite_pos ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (ge_ite_neg ?_ ?_); refine ge_ite_neg ?_ ?_; sys_cond)
  | (sys_fits (g_ite _ ?_ ?_); refine g_ite_h _ (fun hc => ?_) (fun hc => ?_))
  | (sys_fits (ge_ite _ ?_ ?_); refine ge_ite _ ?_ ?_)
  | (sys_phead dite; sys_fits (g_dite _ (fun _ => ?_) (fun _ => ?_)); refine g_dite _ (fun _ => ?_) (fun _ => ?_))
  | (sys_phead dite; sys_fits (ge_dite _ (fun _ => ?_) (fun _ => ?_)); refine ge_dite _ (fun _ => ?_) (fun _ => ?_))
  | (sys_phead ForIn.forIn; sys_fits (g_forInList _ _ _ (fun _ _ => ?_) ?_); refine g_forInList _ _ _ (fun _ _ => ?_) ?_)
  | (sys_fits (g_natFix _ _ (fun _ _ _ => ?_) _); refine g_natFix _ _ (fun _ _ _ => ?_) _)
  | ev_cases
  | ev_casesOn
  | split
  | (sys_side_not; unfold liftM)
  | sys_inline
  | (rw [hEL]; sys_inline))

open Lean Meta in
/-- Does `f`'s body contain a system-access trap to EL3 (`AArch64_SystemAccessTrap EL3 _`)? Such roots take the
sysreg EL3 trap gap `hT : EL3SysTrapsAt W sX` (boss D1); no other root does. -/
meta def sysHasSpmTest (f : Expr) : MetaM Bool := do
  let some n := f.constName? | return false
  let some v := (← getConstInfo n).value? | return false
  return (v.find? fun x => x.constName? == some `ArmFull.Functions._get_MDSCR_EL1_Type_EnSPM).isSome

open Lean Meta in
meta def sysHasPmuRead (f : Expr) : MetaM Bool := do
  let some n := f.constName? | return false
  let some v := (← getConstInfo n).value? | return false
  return (v.find? fun x => match x.constName? with
    | some c => c.toString.endsWith "PMUSERENR_EL0"
    | none => false).isSome

open Lean Meta in
meta def sysHasMdselr (f : Expr) : MetaM Bool := do
  let some n := f.constName? | return false
  let some v := (← getConstInfo n).value? | return false
  return (v.find? fun x => x.isConstOf `ArmFull.Functions.EffectiveMDSELR_EL1_BANK).isSome

open Lean Meta in
meta def sysHasEL3Trap (f : Expr) : MetaM Bool := do
  let some n := f.constName? | return false
  let some v := (← getConstInfo n).value? | return false
  return (v.find? fun x =>
    x.isAppOf `ArmFull.Functions.AArch64_SystemAccessTrap && x.getAppNumArgs ≥ 1 &&
      (match (x.getArg! 0).consumeMData.constName? with
       | some c => c.toString.endsWith "EL3"
       | none => false)).isSome

open Lean Elab Term Meta in
/-- The mode-`mode` statement of `f`: `∀ W sX [hWd] [hW] xs, G Pre Is (ExecW sX) (ExcTakenDone W sX) (f xs)`.
Modes 0 (strong) and 1 (terminal) take `hWd : W.Pairwise Disj` and, given a write list `U`,
`hW : ∀ l ∈ U, l ∈ W`. -/
meta def sysStmt (mode : Nat) (f : Expr) (U? : Option (List Expr)) (UE? : Option Expr := none) : TermElabM Expr := do
  withLocalDeclD `W (Lean.mkConst ``Footprint) fun W => withLocalDeclD `sX (Lean.mkConst ``State) fun sX => do
    let mut hs : Array (Name × Expr) := #[]
    let fpTy ← elabTerm (← `(WriteFpOK $(← exprToSyntax W))) none
    let a64Ty ← elabTerm (← `(($(← exprToSyntax sX) : State).regs.PSTATE.nRW = 0#1)) none
    synthesizeSyntheticMVarsNoPostponing
    hs := hs.push (`hFp, ← instantiateMVars fpTy)
    hs := hs.push (`ha64, ← instantiateMVars a64Ty)
    if mode < 2 then
      hs := hs.push (`hWd, ← mkAppM ``List.Pairwise #[Lean.mkConst ``Exception.Disj, W])
      let UL? ← match UE?, U? with
        | some ue, _ => pure (some ue)
        | none, some U => pure (some (← mkListLit (Lean.mkConst ``Loc) U))
        | none, none => pure none
      if let some UL := UL? then
        let ty ← elabTerm (← `(∀ l ∈ $(← exprToSyntax UL), l ∈ $(← exprToSyntax W))) none
        synthesizeSyntheticMVarsNoPostponing
        hs := hs.push (`hW, ← instantiateMVars ty)
      if (← sysHasEL3Trap f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.EL3SysTrapsAt then
        hs := hs.push (`hT, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.EL3SysTrapsAt #[W, sX])
      if (← sysHasPmuRead f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.PerfOffAt then
        hs := hs.push (`hP, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.PerfOffAt #[W, sX])
      if (← sysHasSpmTest f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.SpmOffAt then
        hs := hs.push (`hS, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.SpmOffAt #[W, sX])
      if (← sysHasMdselr f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.dbgCfgLocs then
        let dTy ← elabTerm (← `(IsaWitness.Std.DebugResourcesWellFormed ($(← exprToSyntax sX) : State).regs)) none
        let dcl ← exprToSyntax (Lean.mkConst `IsaWitness.Std.Cycle.Proof.dbgCfgLocs)
        let dwTy ← elabTerm (← `(∀ k ∈ ($dcl : List Loc), ∀ l ∈ $(← exprToSyntax W),
          IsaWitness.Std.UserView.LocAlg.overlap k l = false)) none
        synthesizeSyntheticMVarsNoPostponing
        hs := hs.push (`hD, ← instantiateMVars dTy)
        hs := hs.push (`hDW, ← instantiateMVars dwTy)
    withLocalDeclsDND hs fun hv => do
      forallTelescope (← inferType f) fun xs _ => do
        let inv ← mkAppM ``ExecInvW #[W, sX]
        let ew ← mkAppM ``ExecW #[sX]
        let e ← mkAppM ``ExcTakenDone #[W, sX]
        let (pre, is) := match mode with | 0 => (inv, inv) | 1 => (inv, ew) | _ => (ew, ew)
        let body ← mkAppM ``G #[pre, is, ew, e, mkAppN f xs]
        -- Per-register system-register functions: the transfer register index `t : Int` is an argument
        -- precondition `0 ≤ t ∧ t ≤ 31` (boss 22:46Z; the dispatcher passes `UInt` of the 5-bit `Rt`).
        let fs := (f.constName?.getD .anonymous).toString
        let isPerReg := (fs.splitOn "_SysRegRead_").length > 1 || (fs.splitOn "_SysRegWrite_").length > 1
        let tIdx? ← xs.findIdxM? fun x => do
          return (← x.fvarId!.getUserName) == `t && (← isDefEq (← inferType x) (Lean.mkConst ``Int))
        match isPerReg, tIdx? with
        | true, some i =>
          let t := xs[i]!
          let ty ← elabTerm (← `(0 ≤ $(← exprToSyntax t) ∧ $(← exprToSyntax t) ≤ 31)) none
          synthesizeSyntheticMVarsNoPostponing
          withLocalDeclD `ht (← instantiateMVars ty) fun ht =>
            mkForallFVars (#[W, sX] ++ hv ++ xs ++ #[ht]) body
        | _, _ => mkForallFVars (#[W, sX] ++ hv ++ xs) body

open Lean Elab Term Meta in
/-- The literal list `L` of a membership goal `∀ l ∈ L, l ∈ W`. -/
meta def memGoalList? (ty : Expr) : MetaM (Option (List Expr)) := do
  forallTelescopeReducing ty fun xs _ => do
    unless xs.size == 2 do return none
    let hlT ← instantiateMVars (← inferType xs[1]!)
    unless hlT.isAppOf ``Membership.mem do return none
    for a in hlT.getAppArgs do
      if let some (_, es) := a.listLit? then return some es
      if a.isAppOf ``List.nil then return some []
    return none

open Lean Elab Term Meta Tactic in
/-- Worklist driver: each `sys_step` runs under its own heartbeat budget (`SYS_GEN_STEP_HB`, default 200k), the whole
pass under a wall-clock cap (`SYS_GEN_WALL_MS`, default 600000); a goal no step applies to (or past the cap) is kept
open, never an error. Appends `steps/open/ms` to `SYS_GEN_STATS`. -/
elab "sys_steps" : tactic => do
  let stepHb := ((← IO.getEnv "SYS_GEN_STEP_HB").bind String.toNat?).getD 200000
  let wall := ((← IO.getEnv "SYS_GEN_WALL_MS").bind String.toNat?).getD 600000
  let maxSteps := ((← IO.getEnv "SYS_GEN_MAX_STEPS").bind String.toNat?).getD 20000
  let mut noProg := 0
  let t0 ← IO.monoMsNow
  let mut work := ← getGoals
  let mut stuck : Array MVarId := #[]
  let mut steps := 0
  let mut capped := 0
  while true do
    match work with
    | [] => break
    | g :: rest =>
      work := rest
      if ← g.isAssigned then continue
      if (← IO.monoMsNow) - t0 > wall || steps ≥ maxSteps then
        stuck := stuck.push g; capped := capped + 1; continue
      if let some path ← IO.getEnv "SYS_GEN_TRACE" then
        let ty ← instantiateMVars (← g.getType)
        let p := if ty.isAppOf ``G || ty.isAppOf ``GE then ty.getAppArgs.back! else ty
        let hd := match p.getAppFn.constName? with | some c => toString c | none => "?"
        let h ← IO.FS.Handle.mk path .append
        h.putStrLn s!"{steps}\t{work.length}\t{stuck.size}\t{(← IO.monoMsNow) - t0}\t{p.approxDepth}\t{hd}"
        h.flush
      let saved ← saveState
      setGoals [g]
      let ok ← tryCatchRuntimeEx
        (do
          withTheReader Core.Context (fun c => { c with maxHeartbeats := stepHb * 1000 }) <|
            Core.withCurrHeartbeats <| evalTactic (← `(tactic| sys_step))
          pure true)
        (fun _ => do saved.restore; pure false)
      let gs ← if ok then getGoals else pure []
      let same ← if ok then (match gs with
          | [g'] => do
            let a ← instantiateMVars (← g.getType)
            let b ← instantiateMVars (← g'.getType)
            pure (a == b && (← g.getDecl).lctx.numIndices == (← g'.getDecl).lctx.numIndices)
          | _ => pure false) else pure false
      if ok && same then
        saved.restore
        noProg := noProg + 1
        stuck := stuck.push g
      else if ok then
        steps := steps + 1
        work := gs ++ work
      else
        stuck := stuck.push g
  setGoals stuck.toList
  if let some path ← IO.getEnv "SYS_GEN_OPEN" then
    let h ← IO.FS.Handle.mk path .append
    let mut k := 0
    for g in stuck do
      k := k + 1
      let txt ← tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) <| Core.withCurrHeartbeats <|
          g.withContext do
            let mut out := ""
            for d in (← getLCtx) do
              unless d.isImplementationDetail do
                let ty ← instantiateMVars d.type
                if (← Meta.isProp ty) then
                  out := out ++ s!"  {d.userName} : {((← ppExpr ty).pretty.replace "\n" " ").take 200}\n"
            let ty ← instantiateMVars (← g.getType)
            let p := if ty.isAppOf ``G || ty.isAppOf ``GE then ty.getAppArgs.back! else ty
            let mut inv := ""
            if ty.isAppOf ``G || ty.isAppOf ``GE then
              let args0 := ty.getAppArgs
              for i in [0:4] do
                inv := inv ++ s!"  inv{i}: {((← ppExpr args0[i]!).pretty.replace "\n" " ").take 120}\n"
            pure (out ++ inv ++ s!"  ⊢ {(if ty.isAppOf ``GE then "GE " else "")}{((← ppExpr p).pretty.replace "\n" " ").take 400}"))
        (fun _ => pure "  (pp failed)")
      h.putStrLn s!"## open {k}\n{txt}"
    h.flush
  if let some path ← IO.getEnv "SYS_GEN_STATS" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s!"steps={steps}\topen={stuck.size}\tcapped={capped}\tnoprog={noProg}\tms={(← IO.monoMsNow) - t0}"

open Lean Elab Term Meta Tactic in
/-- Run the proof of `stmt` for function `n`; the unsolved goals (or none on an error). -/
meta def sysRun (n : Name) (stmt : Expr) (mode : Nat) (hasW : Bool) (_ : Nat) :
    TermElabM (Option (Expr × List MVarId)) := do
  let mv ← mkFreshExprMVar stmt .syntheticOpaque
  if let some path ← IO.getEnv "SYS_GEN_WLOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s!"## {n} m{mode}"
  if let some path ← IO.getEnv "SYS_GEN_STATS" then
    let h ← IO.FS.Handle.mk path .append
    h.putStr s!"{n}\tm{mode}\t"
  let fn : TSyntax `ident := mkCIdent n
  let hWd := mkIdent `hWd
  let hFp := mkIdent `hFp
  let ha64 := mkIdent `ha64
  let hW := mkIdent `hW
  let hT := mkIdent `hT
  let names ← forallTelescope stmt fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  let opt : List Name := [`hWd, `hW, `hT, `hP, `hS, `hD, `hDW]
  let mut ids : Array (TSyntax `ident) := #[hFp, ha64]
  if mode != 2 then
    for o in opt do
      if names.contains o then ids := ids.push (mkIdent o)
  let introT ← `(tactic| intro W sX $ids*)
  let tac ← `(tactic| ($introT:tactic; intros; (first | (delta $fn:ident; ev_head WellFounded.Nat.fix) | (delta $fn:ident; ev_head_unary) | unfold $fn:ident); sys_steps))
  tryCatchRuntimeEx
    (do
      let gs ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 * 1000, maxRecDepth := 100000 }) do
        Core.withCurrHeartbeats <| Tactic.run mv.mvarId! (evalTactic tac)
      return some (mv, gs))
    (fun ex => do
      if (← IO.getEnv "SYS_GEN_DEBUG").isSome then
        IO.eprintln s!"[sys_gen] {n} m{mode}: {(← ex.toMessageData.toString).take 400}"
      return none)

/-- Matchers and other compiler auxiliaries: never callees (the step layer splits them). -/
meta def isAuxNameG (n : Lean.Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_"
  | _ => true

/-- The generator's namespace (lemmas `okS.f`/`okT.f`/`okW.f`, failure markers `failS.f`/`failW.f`). -/
meta def nsG : Lean.Name := `IsaWitness.Std.Cycle.Proof.SysGen

/-- A usable lemma for `n` in mode `m` (0 strong, 1 terminal, 2 weak). -/
meta def hasLemma (env : Lean.Environment) (n : Lean.Name) (m : Nat) : Bool :=
  match m with
  | 0 => env.contains (nsG ++ `okS ++ n)
  | 1 => env.contains (nsG ++ `okS ++ n) || env.contains (nsG ++ `okT ++ n)
  | _ => env.contains (nsG ++ `okW ++ n)

/-- `n` already failed in mode `m` (a strong failure is a terminal-only lemma or a `failS` marker). -/
meta def hasFailed (env : Lean.Environment) (n : Lean.Name) (m : Nat) : Bool :=
  match m with
  | 0 => env.contains (nsG ++ `failS ++ n) || env.contains (nsG ++ `okT ++ n)
  | 1 => env.contains (nsG ++ `failS ++ n)
  | _ => env.contains (nsG ++ `failW ++ n)

open Lean Meta in
/-- The mode of a program goal, and the first Sail call on its spine (through `bind`/`ExceptT.run`/lifts). -/
meta def goalCall? (t : Expr) : Option (Nat × Expr) := Id.run do
  unless t.isAppOf ``G || t.isAppOf ``GE do return none
  let args := t.getAppArgs
  let mode := if args[0]! == args[1]! then (if args[0]!.isAppOf ``ExecInvW then 0 else 2) else 1
  let mut p := args.back!
  for _ in [0:64] do
    if p.getAppFn.constName? == some ``ExceptT.run then p := p.getAppArgs.back!; continue
    if p.isAppOfArity ``Bind.bind 6 then p := p.getArg! 4; continue
    if p.isAppOf ``MonadLiftT.monadLift || p.isAppOf ``ExceptT.lift || p.isAppOf ``MonadLift.monadLift then
      p := p.getAppArgs.back!; continue
    break
  return some (mode, p)

open Lean Meta in
/-- A leftover goal blocked on a Sail function with neither a lemma nor a failure in the goal's mode. -/
meta def missingCallee? (g : MVarId) : MetaM (Option (Name × Nat)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (mode, p) := goalCall? t | return none
  let some n := p.getAppFn.constName? | return none
  unless (`ArmFull.Functions).isPrefixOf n do return none
  if isAuxNameG n then return none
  let env ← getEnv
  if hasLemma env n mode || hasFailed env n mode then return none
  return some (n, mode)

open Lean Meta in
/-- A leftover goal at a register write (a strong-mode failure the terminal mode may fix). -/
meta def writeGoal (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, p) := goalCall? t | return false
  let some n := p.getAppFn.constName? | return false
  return writeHeadsG.contains n

open Lean Meta in
meta def goalStr (g : MVarId) : MetaM String := g.withContext do
  let t ← instantiateMVars (← g.getType)
  match goalCall? t with
  | some (_, p) => return ((← ppExpr p).pretty.replace "\n" " ").take 160 |>.toString
  | none => return ((← ppExpr t).pretty.replace "\n" " ").take 160 |>.toString

/- An attempt's result `(ok, miss, write, why)`: proved; else the first missing callee (to generate first), whether
a write blocked the strong mode, and a reason (a tuple: no new types). -/

open Lean Elab Term Meta in
/-- Try the mode-`mode` lemma `pfx.n` (strong/terminal: harvest pass then proof pass). -/
meta def sysAttempt (n : Name) (mode : Nat) (pfx : Name) (hb : Nat) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) := do
  let lem := nsG ++ pfx ++ n
  if (← getEnv).contains lem then return (true, [], false, "")
  let saved ← saveState
  let f ← mkConstWithFreshMVarLevels n
  let fail (a : (Bool × List (Lean.Name × Nat) × Bool × String)) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) := do
    if (← IO.getEnv "SYS_GEN_DEBUG").isSome then IO.eprintln s!"[sys_gen] {n} m{mode}: {a.2.2.2}"
    saved.restore
    return a
  let classify (gs : List MVarId) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) :=
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 * 1000 }) <| Core.withCurrHeartbeats do
    let mut miss : List (Lean.Name × Nat) := []
    for g in gs do
      if let some m ← missingCallee? g then
        unless miss.contains m do miss := miss ++ [m]
    unless miss.isEmpty do
      return (false, miss, false, s!"needs {miss.length}: {miss.head!.1} m{miss.head!.2}")
    let w ← gs.anyM (fun g => (writeGoal g : MetaM Bool))
    let mut why := ""
    for g in gs do
      if (← g.withContext do memGoalList? (← instantiateMVars (← g.getType))).isNone then
        why := ← goalStr g; break
    return (false, [], w, s!"open: {why}")
  let mut U? : Option (List Expr) := none
  -- Single pass: `hW` over a write list held as an opaque metavariable (nothing in the pass can assign it); the
  -- collected writes are filled in afterwards and the membership side goals closed. Any mismatch: two passes.
  if mode < 2 && (← IO.getEnv "SYS_GEN_TWOPASS").isNone then
    let Umv ← mkFreshExprMVar (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Loc)) .syntheticOpaque
    let stmt1 ← sysStmt mode f none (some Umv)
    let r1 ← sysRun n stmt1 mode true hb
    if let some (mv1, gs) := r1 then
      let mut U : Array Expr := #[]
      let mut mems : List MVarId := []
      let mut open_ : List MVarId := []
      let mut bad := false
      for g in gs do
        match ← g.withContext do memGoalList? (← instantiateMVars (← g.getType)) with
        | some es =>
          mems := mems ++ [g]
          for e in es do
            let e ← instantiateMVars e
            if e.hasFVar || e.hasMVar then bad := true
            unless U.contains e do U := U.push e
        | none => open_ := open_ ++ [g]
      if !open_.isEmpty then return ← fail (← classify open_)
      if !bad then
        -- callee `hW` applications may already have unified the list (it is then one of the lists the two-pass
        -- run would union, so the hypothesis is no larger); otherwise fill in the collected writes
        unless ← Umv.mvarId!.isAssigned do
          Umv.mvarId!.assign (← mkListLit (Lean.mkConst ``Loc) U.toList)
        let closeT ← `(tactic| first | sys_le | (sys_side; assumption) | (sys_side; sys_mem) | (sys_side; sys_el_eq))
        let mut allClosed := true
        for g in mems do
          let rest ← tryCatchRuntimeEx (do
              withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 * 1000 }) <| Core.withCurrHeartbeats <|
                Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic closeT))
            (fun _ => pure [g])
          unless rest.isEmpty do allClosed := false
        if allClosed then
          let v ← instantiateMVars mv1
          let stmt ← instantiateMVars stmt1
          if !(v.hasMVar || v.hasSorry || stmt.hasMVar || stmt.hasLevelMVar || v.hasLevelMVar) then
            let lvls := (collectLevelParams {} stmt).params.toList
            let okAdd ← try
                addDecl (Declaration.thmDecl { name := lem, levelParams := lvls, type := stmt, value := v }); pure true
              catch _ => pure false
            if okAdd then
              let ax ← Lean.collectAxioms lem
              if ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x)) then
                return ← fail (false, [], false, "axioms")
              if let some p ← IO.getEnv "SYS_GEN_STATS" then
                let h ← IO.FS.Handle.mk p .append
                h.putStrLn s!"{n}\tsingle-pass OK"
              return (true, [], false, "")
    if let some p ← IO.getEnv "SYS_GEN_STATS" then
      let h ← IO.FS.Handle.mk p .append
      let why ← match r1 with
        | none => pure "run error"
        | some (mv1, gs) => do
          let v ← instantiateMVars mv1
          pure s!"gs={gs.length} Uassigned={← Umv.mvarId!.isAssigned} vMVar={v.hasMVar} vSorry={v.hasSorry} U={(← instantiateMVars Umv).approxDepth}"
      h.putStrLn s!"{n}\tsingle-pass FALLBACK {why}"
    saved.restore
  if mode < 2 then
    let stmt1 ← sysStmt mode f none
    sysRecRef.set #[]; sysModeRef.set 1
    let r1 ← sysRun n stmt1 mode false hb
    sysModeRef.set 0
    let some (_, gs) := r1 | return ← fail (false, [], false, "pass 1 error")
    let mut U : Array Expr := #[]
    let mut open_ : List MVarId := []
    for g in gs do
      match ← g.withContext do memGoalList? (← instantiateMVars (← g.getType)) with
      | some es => for e in es do
          let e ← instantiateMVars e
          if e.hasFVar || e.hasMVar then return ← fail (false, [], false, "write location depends on a local")
          unless U.contains e do U := U.push e
      | none => open_ := open_ ++ [g]
    unless open_.isEmpty do return ← fail (← classify open_)
    saved.restore
    U? := some U.toList
  let stmt ← sysStmt mode f U?
  if U?.isSome && (← IO.getEnv "SYS_GEN_NOREPLAY").isNone then
    sysCurRef.set 0; sysModeRef.set 2
  let r2 ← sysRun n stmt mode U?.isSome hb
  sysModeRef.set 0
  let some (mv, gs) := r2 | return ← fail (false, [], false, "pass 2 error")
  unless gs.isEmpty do return ← fail (← classify gs)
  let v ← instantiateMVars mv
  let stmt ← instantiateMVars stmt
  if v.hasMVar || v.hasSorry || stmt.hasMVar || stmt.hasLevelMVar || v.hasLevelMVar then
    return ← fail (false, [], false, "unassigned metavariables or a placeholder proof")
  let lvls := (collectLevelParams {} stmt).params.toList
  try
    addDecl (Declaration.thmDecl { name := lem, levelParams := lvls, type := stmt, value := v })
  catch ex => return ← fail (false, [], false, s!"kernel: {(← ex.toMessageData.toString).take 300}")
  let ax ← Lean.collectAxioms lem
  if ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x)) then
    return ← fail (false, [], false, "axioms")
  return (true, [], false, "")

open Lean Elab Term Meta in
/-- `sysAttempt` under a fresh heartbeat budget, any exception (including a runtime limit) a failure. -/
meta def sysAttemptSafe (n : Name) (mode : Nat) (pfx : Name) (hb : Nat) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 * 1000 }) <|
      Core.withCurrHeartbeats <| sysAttempt n mode pfx hb)
    (fun ex => do
      let why := s!"escaped: {((← ex.toMessageData.toString).take 200)}"
      if (← IO.getEnv "SYS_GEN_DEBUG").isSome then IO.eprintln s!"[sys_gen] {n} m{mode} {why}"
      saved.restore
      return (false, [], false, why))

open Lean Elab Term Meta in
meta def addMarker (pfx n : Name) : TermElabM Unit := do
  let nm := nsG ++ pfx ++ n
  unless (← getEnv).contains nm do
    let ty := Lean.mkConst ``True
    let val := Lean.mkConst ``True.intro
    addDecl (Declaration.thmDecl { name := nm, levelParams := [], type := ty, value := val })

open Lean Elab Term Meta in
meta def logLine (line : String) : TermElabM Unit := do
  if let some path ← IO.getEnv "SYS_GEN_LOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn line

open Lean Elab Term Meta in
/-- Demand-driven generation: make a mode-`mode` lemma for `n` (mode 0/1: strong, else terminal; 2: weak),
generating the callees its proof stops at first; on failure leave a marker (callers may then inline `n`). -/
meta partial def sysEnsure (n : Name) (mode : Nat) (hb : Nat) (stack : List Name) : TermElabM Bool := do
  let env ← getEnv
  if hasLemma env n mode then return true
  if hasFailed env n mode then return false
  if stack.contains n || stack.length > 200 then return false
  let mut tried : List (Name × Nat) := []
  let mut lastWhy := ""
  -- per-root budget (SYS_GEN_ROOT_MS): a root still open past it is recorded open (FAIL, named), not retried
  let rootCap := ((← IO.getEnv "SYS_GEN_ROOT_MS").bind String.toNat?).getD 0
  let rootT0 ← IO.monoMsNow
  for _ in [0:40] do
    if stack.isEmpty && rootCap > 0 && (← IO.monoMsNow) - rootT0 > rootCap then
      lastWhy := s!"root time cap {rootCap} ms; last: {lastWhy}"; break
    let t0 ← IO.monoMsNow
    let (a, m') ← if mode == 2 then pure (← sysAttemptSafe n 2 `okW hb, 2) else do
      let a ← sysAttemptSafe n 0 `okS hb
      let ns := n.toString
      -- per-register roots are strong-only, except the MDSELR family (decision 106a): its summary is terminal (okT)
      let perReg := ((ns.splitOn "_SysRegRead_").length > 1 || (ns.splitOn "_SysRegWrite_").length > 1) &&
        !(← sysHasMdselr (Lean.mkConst n))
      if a.1 || !a.2.1.isEmpty || (← IO.getEnv "SYS_GEN_SONLY").isSome || perReg then pure (a, 0)
      else pure (← sysAttemptSafe n 1 `okT hb, 1)
    logLine s!"{n}\tm{m'}\t{if a.1 then "OK" else "--"}\t{(← IO.monoMsNow) - t0}\t{a.2.2.2}"
    if a.1 then return true
    lastWhy := a.2.2.2
    -- generate every callee this pass was blocked on before retrying (one retry per batch, not per callee)
    let fresh := a.2.1.filter (fun m => !tried.contains m)
    if fresh.isEmpty then break
    for (g, gm) in fresh do
      tried := (g, gm) :: tried
      discard <| sysEnsure g gm hb (n :: stack)
  addMarker (if mode == 2 then `failW else `failS) n
  logLine s!"{n}\tm{mode}\tFAIL\t0\t{lastWhy}"
  return false

open Lean Elab Command Meta in
/-- Demand-driven closure from each root: its strong (else terminal) lemma, callees generated on demand. -/
elab "#sys_gen_roots " roots:ident* : command => do
  let hb := min 4000000 ((← IO.getEnv "SYS_GEN_HB").bind String.toNat? |>.getD 400000)
  -- Stop list: exception-entry and IMPLEMENTATION DEFINED callees are never descended into; a goal that reaches
  -- one is recorded open (named) at once, instead of spending minutes on a lemma that cannot be strong/terminal.
  liftTermElabM <| for n in sysStopList ++ (← sysEnvStop) ++ sysAlwaysInline do
    addMarker `failS n
    addMarker `failW n
  for r in roots do
    let t0 ← IO.monoMsNow
    let ok ← liftTermElabM <| sysEnsure r.getId 0 hb []
    let env ← getEnv
    let mode := if env.contains (nsG ++ `okS ++ r.getId) then "S" else if env.contains (nsG ++ `okT ++ r.getId) then "T" else "FAIL"
    logInfo m!"#sys_gen_roots {r.getId}: {if ok then mode else "FAIL"} ({(← IO.monoMsNow) - t0} ms)"

#print axioms g_runSME
#print axioms ge_bind
#print axioms g_forInList

end IsaWitness.Std.Cycle.Proof.SysGen
