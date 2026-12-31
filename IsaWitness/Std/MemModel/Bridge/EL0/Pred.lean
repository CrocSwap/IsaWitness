/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.EL0.Closure
public import IsaWitness.Std.MemModel.Bridge.Covered.Builders
public noncomputable section
/-!
# `ZP A B`: no valued NV2 write, and a normal return lands in `B` (D2703)

`ZP A B p`: from every state in `A`, the events `p` appends contain no valued NV2 register-memory
write (`nv2b`), and every normal result of `p` is in `B`. The state predicates used are `EL0`
(`PSTATE.EL = 0`), `TT` (any state) and `FF` (no state). The four modes the generator
(`EL0/Gen.lean`) proves functions in are: keep, `ZP EL0 EL0`; exit, `ZP EL0 TT`; anywhere,
`ZP TT TT`; and no return, `ZP TT FF` (exception entry, which ends by raising).

Side conditions are stated as `RS A B` (a step that keeps the registers), `WS A B r v` (a write of
`v` to `r`) and `Imp A B`, each closed by a lemma for the predicates above, so a write that changes
`EL` is admitted only where the mode's postcondition allows it.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Covered (Post PostE)

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.EL0

/-- No statistical-profiling sample is in flight. -/
@[expose] def Idle (s : St) : Prop := ArmFull.Register.SPESampleInFlight.get s.regs = false

/-- The profiling-buffer limit register: the control D2720 freezes. -/
@[expose] def speKey (r : ArmFull.Regs) : BitVec 64 := ArmFull.Register.PMBLIMITR_EL1.get r

/-- The profiling buffer is disabled (`PMBLIMITR_EL1.E = 0`), so statistical profiling is off
(`EL0/Spe.lean`). -/
@[expose] def SpeOff (s : St) : Prop := _get_PMBLIMITR_EL1_Type_E (speKey s.regs) = 0#1

/-- The state is at AArch64 EL0, with no profiling sample in flight and profiling off. -/
@[expose] def EL0 (s : St) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ Idle s ∧ SpeOff s
/-- Any state with no profiling sample in flight. -/
@[expose] def TT (s : St) : Prop := Idle s
/-- No state. -/
@[expose] def FF (_ : St) : Prop := False

/-- A logged event is not a valued NV2 or statistical-profiling write. -/
@[expose] def nv2b : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memWrite _ _ _ (.AK_arch (.SAcc_NV2 _)) (some _) _ => false
  | .memWrite _ _ _ (.AK_arch (.SAcc_SPE _)) (some _) _ => false
  | _ => true

/-- From `A`: the appended events have no valued NV2 write, and a normal return is in `B`. -/
@[expose] def ZP (A B : St → Prop) {α : Type} (p : M α) : Prop :=
  ∀ s : St, A s →
    (∃ d, (finSt (p s)).events.toList = s.events.toList ++ d ∧ ∀ e ∈ d, nv2b e = true) ∧
    (∀ a t, p s = .ok a t → B t) ∧ (Idle s → Idle (finSt (p s)))

/-- `ZP A B p`, and every SEE error of `p` from `A` is raised in an `EL0` state (D2743): the
error-state component that carries the SEE retry of `__DecodeExecute`. The generator
(`EL0/Gen.lean`) proves `ZPS`; `zp_of_zps` forgets the component. -/
@[expose] def ZPS (A B : St → Prop) {α : Type} (p : M α) : Prop :=
  ∀ s : St, A s →
    (∃ d, (finSt (p s)).events.toList = s.events.toList ++ d ∧ ∀ e ∈ d, nv2b e = true) ∧
    (∀ a t, p s = .ok a t → B t) ∧ (Idle s → Idle (finSt (p s))) ∧
    (∀ e t, p s = .error e t → seeErr e = true → EL0 t)

theorem zp_of_zps {A B : St → Prop} {α : Type} {p : M α} (h : ZPS A B p) : ZP A B p :=
  fun s hs => let ⟨e, k, i, _⟩ := h s hs; ⟨e, k, i⟩

/-! ## The predicates depend only on the registers -/

theorem el0_of_regs {s t : St} (h : t.regs = s.regs) (hs : EL0 s) : EL0 t := by
  unfold EL0 Idle SpeOff at *; rw [h]; exact hs
theorem tt_of_regs {s t : St} (h : t.regs = s.regs) (hs : TT s) : TT t := by
  unfold TT Idle at *; rw [h]; exact hs
theorem idle_of_regs {s t : St} (h : t.regs = s.regs) (hs : Idle s) : Idle t := by
  unfold Idle at *; rw [h]; exact hs
theorem tt_of_el0 {s : St} (h : EL0 s) : TT s := h.2.2.1

/-! ## Side conditions -/

/-- `A` implies `B`. -/
@[expose] def Imp (A B : St → Prop) : Prop := ∀ s, A s → B s
theorem imp_refl (A : St → Prop) : Imp A A := fun _ h => h
theorem imp_ET : Imp EL0 TT := fun _ h => tt_of_el0 h
theorem imp_F (B : St → Prop) : Imp FF B := fun _ h => h.elim

/-- A step from `A` that keeps the registers lands in `B`. -/
@[expose] def RS (A B : St → Prop) : Prop := ∀ s t : St, A s → t.regs = s.regs → B t
theorem rs_EE : RS EL0 EL0 := fun _ _ hs h => el0_of_regs h hs
theorem rs_ET : RS EL0 TT := fun _ _ hs h => tt_of_regs h (tt_of_el0 hs)
theorem rs_TT : RS TT TT := fun _ _ hs h => tt_of_regs h hs
theorem rs_F (B : St → Prop) : RS FF B := fun _ _ h _ => h.elim

/-- Writing `v` to `r` from `A` lands in `B`, and keeps no sample in flight. -/
@[expose] def WS (A B : St → Prop) {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) : Prop :=
  ∀ s : St, A s → B { s with regs := r.set v s.regs } ∧
    (Idle s → Idle { s with regs := r.set v s.regs })

/-- The write keeps no sample in flight. -/
@[expose] def KeepsIdle {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) : Prop :=
  ∀ regs : ArmFull.Regs, ArmFull.Register.SPESampleInFlight.get regs = false → ArmFull.Register.SPESampleInFlight.get (r.set v regs) = false

theorem ws_F {α : Type} (B : St → Prop) (r : RegisterRef ArmFull.Regs α) (v : α) : WS FF B r v :=
  fun _ h => h.elim
theorem ws_TT {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hi : ∀ regs : ArmFull.Regs, ArmFull.Register.SPESampleInFlight.get regs = false →
      ArmFull.Register.SPESampleInFlight.get (r.set v regs) = false) : WS TT TT r v :=
  fun s hs => ⟨hi s.regs hs, fun h => hi s.regs h⟩
theorem ws_ET {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hi : ∀ regs : ArmFull.Regs, ArmFull.Register.SPESampleInFlight.get regs = false →
      ArmFull.Register.SPESampleInFlight.get (r.set v regs) = false) : WS EL0 TT r v :=
  fun s hs => ⟨hi s.regs (tt_of_el0 hs), fun h => hi s.regs h⟩
theorem ws_EE {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hel : ∀ regs : ArmFull.Regs, regs.PSTATE.EL = 0#2 → regs.PSTATE.nRW = 0#1 →
      (r.set v regs).PSTATE.EL = 0#2)
    (hrw : ∀ regs : ArmFull.Regs, regs.PSTATE.EL = 0#2 → regs.PSTATE.nRW = 0#1 →
      (r.set v regs).PSTATE.nRW = 0#1)
    (hi : ∀ regs : ArmFull.Regs, ArmFull.Register.SPESampleInFlight.get regs = false →
      ArmFull.Register.SPESampleInFlight.get (r.set v regs) = false)
    (hk : ∀ regs : ArmFull.Regs, speKey (r.set v regs) = speKey regs) :
    WS EL0 EL0 r v := by
  intro s hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨⟨hel _ h1 h2, hrw _ h1 h2, hi _ h3, ?_⟩, fun h => hi _ h⟩
  unfold SpeOff at h4 ⊢; rw [hk s.regs]; exact h4

/-! ## Rules -/

theorem zp_weaken {A A' B B' : St → Prop} {α : Type} (p : M α) (h : ZPS A' B' p) (ha : Imp A A')
    (hb : Imp B' B) : ZPS A B p := by
  intro s hs
  obtain ⟨e, k, i, x⟩ := h s (ha s hs)
  exact ⟨e, fun a t ht => hb t (k a t ht), i, x⟩

theorem zp_of_same {A B : St → Prop} {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).regs = s.regs)
    (noerr : ∀ s e t, p s = .error e t → False)
    (h : RS A B) : ZPS A B p := by
  intro s hs
  refine ⟨⟨[], by rw [(same s).1, List.append_nil], fun _ h => by cases h⟩, fun a t ht => ?_,
    fun hi => idle_of_regs (same s).2 hi, fun e t he _ => (noerr s e t he).elim⟩
  have := (same s).2; rw [ht] at this
  exact h s t hs this

/-- A throw of `e` from `A`: an SEE error only from `EL0`. -/
@[expose] def ThrowOK (A : St → Prop) (e : Sail.Error ArmFull.exception) : Prop :=
  seeErr e = true → Imp A EL0
theorem throwOK_E (e : Sail.Error ArmFull.exception) : ThrowOK EL0 e := fun _ => imp_refl _
theorem throwOK_F (e : Sail.Error ArmFull.exception) : ThrowOK FF e := fun _ => imp_F _
theorem throwOK_N (A : St → Prop) (e : Sail.Error ArmFull.exception) (h : seeErr e = false) :
    ThrowOK A e := fun h' => by rw [h] at h'; cases h'

theorem zp_pure {A B : St → Prop} {α : Type} (a : α) (h : RS A B) : ZPS A B (pure a : M α) :=
  zp_of_same _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => nomatch h) h
theorem zp_throw {A B : St → Prop} {α : Type} (e : Sail.Error ArmFull.exception)
    (ho : ThrowOK A e) : ZPS A B (EStateM.throw e : M α) := by
  intro s hs
  refine ⟨⟨[], by rw [List.append_nil]; rfl, fun _ h => by cases h⟩, fun a t h => (by cases h),
    fun h => h, fun e' t h hse => ?_⟩
  cases h
  exact ho hse s hs
/-- Any throw from `EL0` (the rethrow of `PreSailME.run`). -/
theorem zp_throwAllE {B : St → Prop} {α : Type} :
    ∀ e : Sail.Error ArmFull.exception, ZPS EL0 B (EStateM.throw e : M α) :=
  fun e => zp_throw e (throwOK_E e)
theorem zp_readReg {A B : St → Prop} {α : Type} (r : RegisterRef ArmFull.Regs α) (h : RS A B) :
    ZPS A B (readReg r : M α) := zp_of_same _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => nomatch h) h
theorem zp_occ {A B : St → Prop} (n : Nat) (h : RS A B) : ZPS A B (occLabel n : M ChoiceLabel) :=
  zp_of_same _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => nomatch h) h
theorem zp_chooseAt {A B : St → Prop} (q : Sail.Primitive) (l : ChoiceLabel) (h : RS A B) :
    ZPS A B (PreSail.chooseAt q l : M q.reflect) :=
  zp_of_same _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => nomatch h) h
theorem zp_choose {A B : St → Prop} (q : Sail.Primitive) (h : RS A B) :
    ZPS A B (PreSail.choose q : M q.reflect) :=
  zp_of_same _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => nomatch h) h

theorem zp_writeReg {A B : St → Prop} {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (h : WS A B r v) : ZPS A B (writeReg r v : M PUnit) := by
  intro s hs
  refine ⟨⟨[], by rw [List.append_nil]; rfl, fun _ h => by cases h⟩, fun a t e => ?_,
    fun hi => (h s hs).2 hi, fun _ _ e _ => nomatch e⟩
  cases e
  exact (h s hs).1

theorem zp_bind {A C : St → Prop} (B : St → Prop) {α β : Type} (p : M α) (f : α → M β)
    (hp : ZPS A B p) (hf : ∀ a, ZPS B C (f a)) : ZPS A C (p >>= f) := by
  intro s hs
  obtain ⟨⟨d1, e1, n1⟩, k1, i1, x1⟩ := hp s hs
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 i1
    change t.events.toList = _ at e1
    obtain ⟨⟨d2, e2, n2⟩, k2, i2, x2⟩ := hf a t (k1 a t hps)
    rw [bind_ok hps]
    refine ⟨⟨d1 ++ d2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩, k2,
      fun hi => i2 (i1 hi), x2⟩
    rcases List.mem_append.1 he with h | h
    · exact n1 e h
    · exact n2 e h
  · rw [hps] at e1 i1
    rw [bind_err hps]
    exact ⟨⟨d1, e1, n1⟩, fun _ _ h => (by cases h), i1,
      fun e u h hse => by cases h; exact x1 x t hps hse⟩

/-- `p >>= k` where every normal result of `p` from `A` satisfies `Q` (a state-dependent
postcondition, e.g. the encoding `__FetchInstr` returns at `EL0`). -/
theorem zp_bind_dep {A C : St → Prop} (B : St → Prop) {α β : Type} (p : M α) (k : α → M β)
    (Q : α → Prop) (hp : ZPS A B p) (hq : ∀ s, A s → ∀ a t, p s = .ok a t → Q a)
    (hk : ∀ a, Q a → ZPS B C (k a)) : ZPS A C (p >>= k) := by
  intro s hs
  obtain ⟨⟨d1, e1, n1⟩, k1, i1, x1⟩ := hp s hs
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 i1
    change t.events.toList = _ at e1
    obtain ⟨⟨d2, e2, n2⟩, k2, i2, x2⟩ := hk a (hq s hs a t hps) t (k1 a t hps)
    rw [bind_ok hps]
    refine ⟨⟨d1 ++ d2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩, k2,
      fun hi => i2 (i1 hi), x2⟩
    rcases List.mem_append.1 he with h | h
    · exact n1 e h
    · exact n2 e h
  · rw [hps] at e1 i1
    rw [bind_err hps]
    exact ⟨⟨d1, e1, n1⟩, fun _ _ h => (by cases h), i1,
      fun e u h hse => by cases h; exact x1 x t hps hse⟩

/-- `p` does not return normally, so what follows it is never run. -/
theorem zp_bind_noret {A C : St → Prop} {α β : Type} (p : M α) (f : α → M β) (hp : ZPS A FF p) :
    ZPS A C (p >>= f) :=
  zp_bind FF p f hp (fun _ s h => h.elim)

/-- A handler runs from the state the body raised in: no sample is in flight there, and an SEE
error was raised at `EL0`. -/
theorem zp_tryCatch {A B : St → Prop} {α : Type} (hA : Imp A TT) (p : M α)
    (g : Sail.Error ArmFull.exception → M α)
    (hp : ZPS A B p) (hg : ∀ x, seeErr x = false → ZPS TT B (g x))
    (hgS : ∀ x, seeErr x = true → ZPS EL0 B (g x)) : ZPS A B (EStateM.tryCatch p g) := by
  intro s hs
  obtain ⟨⟨d1, e1, n1⟩, k1, i1, x1⟩ := hp s hs
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [try_ok hps]
    rw [hps] at e1 i1
    exact ⟨⟨d1, e1, n1⟩, fun a' t' h => k1 a' t' (by rw [hps]; exact h), i1,
      fun _ _ h => nomatch h⟩
  · rw [hps] at e1 i1
    change t.events.toList = _ at e1
    have hgx : (∃ d, (finSt (g x t)).events.toList = t.events.toList ++ d ∧
        ∀ e ∈ d, nv2b e = true) ∧ (∀ a u, g x t = .ok a u → B u) ∧
        (Idle t → Idle (finSt (g x t))) ∧
        (∀ e u, g x t = .error e u → seeErr e = true → EL0 u) := by
      cases hx : seeErr x
      · exact hg x hx t (i1 (hA s hs))
      · exact hgS x hx t (x1 x t hps hx)
    obtain ⟨⟨d2, e2, n2⟩, k2, i2, x2⟩ := hgx
    rw [try_err hps]
    refine ⟨⟨d1 ++ d2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩, k2,
      fun hi => i2 (i1 hi), x2⟩
    rcases List.mem_append.1 he with h | h
    · exact n1 e h
    · exact n2 e h

/-- Sail's `try … catch` (`sailTryCatch`): the handler gets the user exception; any other error
is rethrown. -/
theorem zp_sailTryCatch {A B : St → Prop} {α : Type} (hA : Imp A TT) (p : M α)
    (h : ArmFull.exception → M α)
    (hp : ZPS A B p) (hg : ∀ u, ArmFull.Functions.IsSEE u = false → ZPS TT B (h u))
    (hgS : ∀ u, ArmFull.Functions.IsSEE u = true → ZPS EL0 B (h u)) :
    ZPS A B (ArmFull.sailTryCatch p h) := by
  unfold ArmFull.sailTryCatch Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  refine zp_tryCatch hA p _ hp (fun x hx => ?_) (fun x hx => ?_)
  · cases x with
    | User u => exact hg u hx
    | _ => exact zp_throw _ (throwOK_N _ _ hx)
  · cases x with
    | User u => exact hgS u hx
    | _ => exact zp_throw _ (throwOK_E _)

/-- `readReg PSTATE >>= k` from EL0, with `w.EL = 0` and `w.nRW = 0` for the value `w` read. -/
theorem zp_readPSTATE_bind {B : St → Prop} {β : Type} (k : ArmFull.ProcState → M β)
    (hk : ∀ w : ArmFull.ProcState, w.EL = 0#2 → w.nRW = 0#1 → ZPS EL0 B (k w)) :
    ZPS EL0 B ((readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) >>= k) := by
  intro s hs
  have e : ((readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) >>= k) s =
      k s.regs.PSTATE s := rfl
  rw [e]
  exact hk s.regs.PSTATE hs.1 hs.2.1 s hs

/-- `readReg SPESampleInFlight >>= k`: the value read is `false`. -/
theorem zp_readIdle_bind {A B : St → Prop} {β : Type} (hA : Imp A TT) (k : Bool → M β)
    (hk : ∀ w : Bool, w = false → ZPS A B (k w)) :
    ZPS A B ((readReg ArmFull.Register.SPESampleInFlight : M Bool) >>= k) := by
  intro s hs
  have e : ((readReg ArmFull.Register.SPESampleInFlight : M Bool) >>= k) s =
      k (ArmFull.Register.SPESampleInFlight.get s.regs) s := rfl
  rw [e]
  exact hk _ (hA s hs) s hs

/-- `StatisticalProfilingEnabled () >>= k` from EL0: profiling is off. -/
theorem zp_speEnabled_bind {B : St → Prop} {β : Type} (k : Bool → M β)
    (hv : ∀ s : St, EL0 s → ∀ a t, (StatisticalProfilingEnabled () : M Bool) s = .ok a t →
      a = false)
    (hq : ZPS EL0 EL0 (StatisticalProfilingEnabled () : M Bool)) (hk : ZPS EL0 B (k false)) :
    ZPS EL0 B ((StatisticalProfilingEnabled () : M Bool) >>= k) := by
  have h := zp_bind (C := B) EL0 (StatisticalProfilingEnabled () : M Bool)
    (fun a => if a = false then k a else k false) hq (fun a => by
      by_cases ha : a = false
      · rw [if_pos ha, ha]; exact hk
      · rw [if_neg ha]; exact hk)
  intro s hs
  have hoff := hv s hs
  have e : ((StatisticalProfilingEnabled () : M Bool) >>= k) s =
      ((StatisticalProfilingEnabled () : M Bool) >>=
        fun a => if a = false then k a else k false) s := by
    rcases hps : (StatisticalProfilingEnabled () : M Bool) s with ⟨a, t⟩ | ⟨x, t⟩
    · rw [bind_ok hps, bind_ok hps, if_pos (hoff a t hps)]
    · rw [bind_err hps, bind_err hps]
  rw [e]; exact h s hs

/-- An `ok` run of `p >>= f`, split at the bind. -/
theorem ok_bind {α β : Type} {p : M α} {f : α → M β} {s : St} {b : β} {t : St}
    (h : (p >>= f) s = .ok b t) : ∃ a u, p s = .ok a u ∧ f a u = .ok b t := by
  rcases hp : p s with ⟨a, u⟩ | ⟨e, u⟩
  · rw [bind_ok hp] at h; exact ⟨a, u, rfl, h⟩
  · rw [bind_err hp] at h; cases h

/-- An `ok` run from `A` of a `ZPS A B` program ends in `B`. -/
theorem zp_ok {A B : St → Prop} {α : Type} {p : M α} (hz : ZPS A B p) {s : St} {a : α} {u : St}
    (hs : A s) (h : p s = .ok a u) : B u := (hz s hs).2.1 a u h

/-- A branch whose context is contradictory. -/
theorem zp_false {A B : St → Prop} {α : Type} (p : M α) (h : False) : ZPS A B p := h.elim

theorem zp_ite {A B : St → Prop} {α : Type} (c : Prop) [Decidable c] (p q : M α)
    (hp : c → ZPS A B p) (hq : ¬ c → ZPS A B q) : ZPS A B (if c then p else q) := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp hc
  · rw [if_neg hc]; exact hq hc

theorem zp_iteE {A B : St → Prop} {ε α : Type} (c : Prop) [Decidable c] (p q : ExceptT ε M α)
    (hp : c → ZPS A B p.run) (hq : ¬ c → ZPS A B q.run) : ZPS A B (if c then p else q).run := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp hc
  · rw [if_neg hc]; exact hq hc

theorem zp_log {A B : St → Prop} (e : Sail.ConcurrencyInterfaceV1.Event) (h : nv2b e = true)
    (hr : RS A B) : ZPS A B (PreSail.logEvent e : M Unit) := by
  intro s hs
  refine ⟨⟨[e], by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt], fun e' he => ?_⟩, fun a t ht => ?_, fun hi => ?_,
    fun e' t ht _ => ?_⟩
  · simp only [List.mem_singleton] at he; subst he; exact h
  · simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at ht
    cases ht; exact hr s _ hs rfl
  · exact idle_of_regs (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt]) hi
  · simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at ht

theorem readByte_cases (addr : Nat) (s : St) :
    (∃ v, (PreSail.readByte addr : M _) s = .ok v s) ∨
    (PreSail.readByte addr : M (BitVec 8)) s = .error (.OutOfMemoryRange addr) s := by
  have e : (PreSail.readByte addr : M (BitVec 8)) s =
      match s.mem.get? addr with
      | some b => .ok b s
      | none => .error (.OutOfMemoryRange addr) s := by
    unfold PreSail.readByte
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      MonadState.get]
    cases s.mem.get? addr <;> rfl
  rw [e]
  cases s.mem.get? addr with
  | none => exact .inr rfl
  | some v => exact .inl ⟨v, rfl⟩

theorem readBytes_cases (n addr : Nat) (s : St) :
    (∃ v, (PreSail.readBytes n addr : M _) s = .ok v s) ∨
    (∃ a, (PreSail.readBytes n addr : M ((BitVec (8 * n)) × Option Bool)) s =
      .error (.OutOfMemoryRange a) s) := by
  induction n generalizing addr with
  | zero => exact .inl ⟨_, rfl⟩
  | succ n ih =>
    rcases n with _ | n
    · unfold PreSail.readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_cases addr s with ⟨v, h⟩ | h <;> rw [h]
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · unfold PreSail.readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_cases addr s with ⟨v, h⟩ | h <;> rw [h]
      · rcases ih (addr + 1) with ⟨w, h'⟩ | ⟨e', h'⟩ <;> simp only [h']
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

theorem zp_readBytes {A B : St → Prop} (size addr : Nat) (hr : RS A B) :
    ZPS A B (PreSail.readBytes size addr : M _) := by
  intro s hs
  rcases readBytes_cases size addr s with ⟨v, hit⟩ | ⟨a, miss⟩
  · refine ⟨⟨[], by rw [hit, List.append_nil]; rfl, fun _ h => by cases h⟩,
      fun a t ht => ?_, fun hi => by rw [hit]; exact hi, fun e t ht _ => by rw [hit] at ht; cases ht⟩
    rw [hit] at ht; cases ht; exact hr s s hs rfl
  · refine ⟨⟨[], by rw [miss, List.append_nil]; rfl, fun _ h => by cases h⟩,
      fun a t ht => ?_, fun hi => by rw [miss]; exact hi, fun e t ht hse => ?_⟩
    · rw [miss] at ht; cases ht
    · rw [miss] at ht; cases ht; cases hse

theorem zp_memRead {A B : St → Prop} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (hr : RS A B) :
    ZPS A B (PreSail.sail_mem_read req : M _) := by
  intro s hs
  -- the read logs one event that is not a write, then reads bytes; registers are unchanged
  have hR : RS (fun t => t.regs = s.regs) (fun t => t.regs = s.regs) :=
    fun _ _ h h' => h'.trans h
  have h0 : ZPS (fun t => t.regs = s.regs) (fun t => t.regs = s.regs)
      (PreSail.sail_mem_read req : M _) := by
    unfold PreSail.sail_mem_read
    exact zp_bind _ _ _ (zp_log _ rfl hR) fun _ =>
      zp_bind _ _ _ (zp_readBytes _ _ hR) fun _ => zp_pure _ hR
  have h1 := h0 s rfl
  exact ⟨h1.1, fun a t ht => hr s t hs (h1.2.1 a t ht), h1.2.2.1, h1.2.2.2⟩

theorem zp_memWrite {A B : St → Prop} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : nv2b (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value
      req.tag) = true) (hr : RS A B) :
    ZPS A B (PreSail.sail_mem_write req : M _) := by
  intro s hs
  have hev : (finSt ((PreSail.sail_mem_write req : M _) s)).events.toList =
      s.events.toList ++ [.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind
        req.value req.tag] := by
    unfold PreSail.sail_mem_write
    cases hv : req.value with
    | none =>
      simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bind,
        EStateM.bind, pure, EStateM.pure, finSt]
    | some v =>
      simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, bind, EStateM.bind]
      rw [forM_insert]
      simp [pure, EStateM.pure, finSt]
  have hregs : (finSt ((PreSail.sail_mem_write req : M _) s)).regs = s.regs := by
    unfold PreSail.sail_mem_write
    cases hv : req.value with
    | none =>
      simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bind,
        EStateM.bind, pure, EStateM.pure, finSt]
    | some v =>
      simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, bind, EStateM.bind]
      rw [forM_insert]
      simp [pure, EStateM.pure, finSt]
  refine ⟨⟨_, hev, fun e he => ?_⟩, fun a t ht => ?_, fun hi => idle_of_regs hregs hi,
    fun e t ht _ => ?_⟩
  · simp only [List.mem_singleton] at he; subst he; exact h
  · have : finSt ((PreSail.sail_mem_write req : M _) s) = t := by rw [ht]; rfl
    exact hr s t hs (by rw [← this, hregs])
  · unfold PreSail.sail_mem_write at ht
    cases hv : req.value with
    | none =>
      simp [hv, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind, EStateM.bind, pure, EStateM.pure] at ht
    | some v =>
      simp only [hv, PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind] at ht
      rw [forM_insert] at ht
      simp [pure, EStateM.pure] at ht

theorem zp_assert_bind {A B : St → Prop} {β : Type} (c : Bool) (msg : String) (k : Unit → M β)
    (hk : c = true → ZPS A B (k ())) : ZPS A B (ArmFull.assert c msg >>= k) := by
  cases c with
  | false =>
    intro s _
    exact ⟨⟨[], by rw [List.append_nil]; rfl, fun _ h => by cases h⟩, fun a t h => (by cases h),
      fun h => h, fun e t h hse => by cases h; cases hse⟩
  | true =>
    have e : (ArmFull.assert true msg >>= k) = k () := by funext s; rfl
    rw [e]; exact hk rfl

theorem zp_assert_bindE {A B : St → Prop} {ε β : Type} (c : Bool) (msg : String)
    (f : Unit → ExceptT ε M β) (hf : c = true → ZPS A B (f ()).run) :
    ZPS A B (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false =>
    intro s _
    exact ⟨⟨[], by rw [List.append_nil]; rfl, fun _ h => by cases h⟩, fun a t h => (by cases h),
      fun h => h, fun e t h hse => by cases h; cases hse⟩
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext s; rfl
    rw [e]; exact hf rfl

/-- The closure core for `ZPS A A`, for a register predicate `A`. -/
theorem zpClosed (A : St → Prop) (h : RS A A) : ClosedCore (@ZPS A A) where
  pure := fun a => zp_pure a h
  bind := fun p f hp hf => zp_bind A p f hp hf
  throw := fun e he => zp_throw e (throwOK_N _ e he)
  chooseAt := fun q l => zp_chooseAt q l h

theorem zpClosedE : ClosedCore (@ZPS EL0 EL0) := zpClosed EL0 rs_EE
theorem zpClosedT : ClosedCore (@ZPS TT TT) := zpClosed TT rs_TT

/-! ## Access descriptors (the `Covered` post machinery, for `nv2b`) -/

/-- An access type whose valued writes `nv2b` admits. -/
@[expose] def zT : ArmFull.AccessType → Bool
  | .AccessType_NV2 => false
  | .AccessType_SPE => false
  | _ => true

/-- An access descriptor whose valued writes `nv2b` admits. -/
@[expose] def zOk (d : ArmFull.AccessDescriptor) : Bool := zT d.acctype

theorem nv2b_of_zOk (d : ArmFull.AccessDescriptor) (pa n : Nat) (va : Option Nat) (v : _)
    (tg : _) (h : zOk d = true) :
    nv2b (.memWrite pa n va (AccessDescriptor_to_Access_kind d) (some v) tg) = true := by
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt d <;> rcases d with ⟨t⟩ <;> cases t <;>
    first | rfl | exact Bool.noConfusion (show false = true from h)

theorem zOk_of_acctype (d : ArmFull.AccessDescriptor) (t : ArmFull.AccessType)
    (h : d.acctype = t) (ht : zT t = true) : zOk d = true := by
  unfold zOk; rw [h, ht]

theorem zOk_of_acctype_eq (d d0 : ArmFull.AccessDescriptor) (h : d.acctype = d0.acctype)
    (h0 : zOk d0 = true) : zOk d = true := by
  unfold zOk at h0 ⊢; rw [h]; exact h0

theorem zp_bind_post {A C : St → Prop} (B : St → Prop) {α β : Type} (p : M α) (k : α → M β)
    (Q : α → Prop) (hpost : Post p Q) (hp : ZPS A B p) (hk : ∀ a, Q a → ZPS B C (k a)) :
    ZPS A C (p >>= k) := by
  intro s hs
  obtain ⟨⟨d1, e1, n1⟩, k1, i1, x1⟩ := hp s hs
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 i1
    change t.events.toList = _ at e1
    obtain ⟨⟨d2, e2, n2⟩, k2, i2, x2⟩ := hk a (hpost s a t hps) t (k1 a t hps)
    rw [bind_ok hps]
    refine ⟨⟨d1 ++ d2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩, k2,
      fun hi => i2 (i1 hi), x2⟩
    rcases List.mem_append.1 he with h | h
    · exact n1 e h
    · exact n2 e h
  · rw [hps] at e1 i1
    rw [bind_err hps]
    exact ⟨⟨d1, e1, n1⟩, fun _ _ h => (by cases h), i1,
      fun e u h hse => by cases h; exact x1 x t hps hse⟩

theorem zp_bind_postE {A C : St → Prop} (B : St → Prop) {ε α β : Type} (p : M α)
    (f : α → ExceptT ε M β) (Q : α → Prop) (hpost : Post p Q) (hp : ZPS A B p)
    (hf : ∀ a, Q a → ZPS B C (f a).run) : ZPS A C ((liftM p : ExceptT ε M α) >>= f).run := by
  have e : ((liftM p : ExceptT ε M α) >>= f).run = (p >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift p) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    cases p s <;> rfl
  rw [e]
  exact zp_bind_post B p (fun a => (f a).run) Q hpost hp hf

theorem zp_bindE_post {A C : St → Prop} (B : St → Prop) {ε α β : Type} (x : ExceptT ε M α)
    (f : α → ExceptT ε M β) (Q : α → Prop) (hpost : PostE x Q) (hx : ZPS A B x.run)
    (hf : ∀ a, Q a → ZPS B C (f a).run) (hB : RS B C) : ZPS A C (x >>= f).run := by
  have e : (x >>= f).run = (x.run >>= ExceptT.bindCont f) := rfl
  rw [e]
  refine zp_bind_post B _ _ _ hpost hx ?_
  intro r hr
  cases r with
  | ok a => exact hf a hr
  | error e => exact zp_pure _ hB

/-- `readReg PSTATE` lifted into an early-return block, from EL0. -/
theorem zp_readPSTATE_bindE {B : St → Prop} {ε β : Type} (f : ArmFull.ProcState → ExceptT ε M β)
    (hf : ∀ w : ArmFull.ProcState, w.EL = 0#2 → w.nRW = 0#1 → ZPS EL0 B (f w).run) :
    ZPS EL0 B ((liftM (readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) :
      ExceptT ε M ArmFull.ProcState) >>= f).run := by
  have e : ((liftM (readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) :
      ExceptT ε M ArmFull.ProcState) >>= f).run
      = ((readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift _) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    rfl
  rw [e]
  exact zp_readPSTATE_bind _ hf


/-! ## No SEE error in the `.inl` channel of an early-return block (D2743)

`PreSailME.run` rethrows an `Sail.Error` held as `.error (.inl e)`; the model never builds one
(Sail errors are raised in `M` and lifted). `NI` records it for an early-return block, so the
rethrow is not an SEE error outside `EL0`. -/

/-- No normal result of `p` is an SEE error in the `.inl` channel. -/
@[expose] def NI {β γ : Type} (p : M (Except (Sail.Error ArmFull.exception ⊕ β) γ)) : Prop :=
  ∀ s e t, p s = .ok (.error (.inl e)) t → seeErr e = false

section NI
variable {β : Type}
local notation "ε" => Sail.Error ArmFull.exception ⊕ β

theorem ni_pureE {γ : Type} (a : γ) : NI (pure a : ExceptT ε M γ).run := by
  intro s e t h; cases h
theorem ni_throw {γ : Type} (x : ε) (hx : ∀ e, x = Sum.inl e → seeErr e = false) :
    NI (throwThe ε x : ExceptT ε M γ).run := by
  intro s e t h; cases h; exact hx e rfl
theorem ni_throwSME {γ : Type} (b : β) : NI (ExceptT.run (ArmFull.SailME.throw b : ArmFull.SailME β γ)) := by
  intro s e t h; cases h
theorem ni_throwM {γ : Type} (e : Sail.Error ArmFull.exception) :
    NI (EStateM.throw e : M (Except ε γ)) := by
  intro s e' t h; cases h
theorem ni_liftE {γ : Type} (m : M γ) : NI (ExceptT.lift m : ExceptT ε M γ).run := by
  intro s e t h
  change (Except.ok <$> m) s = _ at h
  rcases hm : m s with ⟨a, u⟩ | ⟨x, u⟩ <;>
    simp [Functor.map, EStateM.map, hm] at h
theorem ni_monadLiftE {γ : Type} (m : M γ) : NI (monadLift m : ExceptT ε M γ).run :=
  ni_liftE m
theorem ni_bindE {γ δ : Type} (x : ExceptT ε M γ) (f : γ → ExceptT ε M δ) (hx : NI x.run)
    (hf : ∀ a, NI (f a).run) : NI (x >>= f).run := by
  intro s e t h
  change (x.run >>= ExceptT.bindCont f) s = _ at h
  cases hxs : x.run s with
  | ok r u =>
    rw [bind_ok hxs] at h
    cases r with
    | ok a => exact hf a u e t h
    | error e' =>
      cases h
      exact hx s e _ hxs
  | error y u => rw [bind_err hxs] at h; cases h
theorem ni_mapE {γ δ : Type} (f : γ → δ) (x : ExceptT ε M γ) (hx : NI x.run) :
    NI (f <$> x).run := by
  rw [map_eq_pure_bind]
  exact ni_bindE _ _ hx (fun a => ni_pureE _)
theorem ni_iteE {γ : Type} (c : Prop) [Decidable c] (p q : ExceptT ε M γ)
    (hp : c → NI p.run) (hq : ¬ c → NI q.run) : NI (if c then p else q).run := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp hc
  · rw [if_neg hc]; exact hq hc
theorem ni_diteE {γ : Type} (c : Prop) [Decidable c] (p : c → ExceptT ε M γ)
    (q : ¬ c → ExceptT ε M γ) (hp : ∀ h, NI (p h).run) (hq : ∀ h, NI (q h).run) :
    NI (dite c p q).run := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc
theorem ni_false {γ : Type} (p : M (Except ε γ)) (h : False) : NI p := h.elim

theorem ni_intLoopE {γ : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → γ → ExceptT ε M (ForInStep γ))
    (hf : ∀ i h b, NI (f i h b).run) (b : γ) (i : Int) (hs : (i - range.start) % range.step = 0) :
    NI (IntRange.forIn'.loop range f b i hs).run := by
  have key : ∀ (n : Nat) (b : γ) (i : Int) (hs : (i - range.start) % range.step = 0),
      (if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat) ≤ n →
      NI (IntRange.forIn'.loop range f b i hs).run := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        exfalso
        simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact ni_pureE _
    | succ n ih =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine ni_bindE _ _ (hf _ _ _) (fun r => ?_)
        cases r with
        | done b' => exact ni_pureE _
        | yield b' =>
          apply ih
          have := range.step_pos
          simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact ni_pureE _
  exact key _ b i hs (Nat.le_refl _)

theorem ni_forInIntE {γ : Type} (r : IntRange) (b : γ) (f : Int → γ → ExceptT ε M (ForInStep γ))
    (hf : ∀ a b, NI (f a b).run) : NI (forIn r b f).run := by
  show NI (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact ni_intLoopE _ _ (fun i _ c => hf i c) _ _ _

theorem ni_forInListE {σ γ : Type} (l : List σ) (b : γ) (f : σ → γ → ExceptT ε M (ForInStep γ))
    (hf : ∀ a b, NI (f a b).run) : NI (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact ni_pureE _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine ni_bindE _ _ (hf _ _) (fun r => ?_)
    cases r with
    | done b' => exact ni_pureE _
    | yield b' => exact ih b'

theorem ni_untilE {γ : Type} (fuel : Nat) (cond : γ → ExceptT ε M Bool) (init : γ)
    (f : γ → ExceptT ε M γ) (hc : ∀ a, NI (cond a).run) (hf : ∀ a, NI (f a).run) :
    NI (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact ni_monadLiftE _
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact ni_bindE _ _ (hf _) (fun x =>
        ni_bindE _ _ (hc x) (fun _ => ni_iteE _ _ _ (fun _ => ni_pureE _) (fun _ => ih _)))

theorem ni_whileE {γ : Type} (fuel : Nat) (cond : γ → ExceptT ε M Bool) (init : γ)
    (f : γ → ExceptT ε M γ) (hc : ∀ a, NI (cond a).run) (hf : ∀ a, NI (f a).run) :
    NI (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact ni_monadLiftE _
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact ni_bindE _ _ (hc _) (fun _ =>
        ni_iteE _ _ _ (fun _ => ni_bindE _ _ (hf _) (fun y => ih y)) (fun _ => ni_pureE _))

end NI

/-- An early-return block from `A`, in any mode: its `.inl` rethrow is not an SEE error. -/
theorem zp_runME_ni {A B : St → Prop} {α : Type}
    (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : ZPS A B m.run) (hni : NI m.run) (hB : RS B B) :
    ZPS A B (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine zp_bind_post B _ _ (fun r => ∀ e, r = .error (.inl e) → seeErr e = false)
    (fun s r t h e he => by subst he; exact hni s e t h) hm (fun r hr => ?_)
  rcases r with (e | e) | e
  · exact zp_throw _ (throwOK_N _ _ (hr e rfl))
  · exact zp_pure _ hB
  · exact zp_pure _ hB

theorem zp_runSME_ni {A B : St → Prop} {α : Type} (m : ArmFull.SailME α α)
    (hm : ZPS A B (ExceptT.run m)) (hni : NI (ExceptT.run m)) (hB : RS B B) :
    ZPS A B (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  exact zp_runME_ni m hm hni hB

end IsaWitness.Std.MemModel.Bridge.EL0
