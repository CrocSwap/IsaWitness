/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WeakPair
public import IsaWitness.ModelIface.Step.TwoRun.SeeResetFetch
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

/-!
# `WalkCongr.EdscrHdeCore`: `WalkRegsEqHDE` & non-`HDE` `_EDSCR` independence

Add-only weakening of `WalkRegsEq` for `k ≥ 1` cycle fetches where the cycle prefix writes
`EDSCR.PipeAdv` (bit 25) and `EDSCR_read` overlays bits 30:29 from `MDCCSR_EL0`, while the
EL0 walk / fetch (`HaltOnBreakpointOrWatchpoint`) reads only `_get_EDSCR_Type_HDE` (bit 14):
* `WalkRegsEqHDE r1 r2`: `WalkRegsEq r1 (Register._EDSCR.set (Register._EDSCR.get r1) r2)`
  together with `_get_EDSCR_Type_HDE (Register._EDSCR.get r1) = _get_EDSCR_Type_HDE (Register._EDSCR.get r2)`.
* `edscr_hde_zero_of_debugOff` / `edscr_hde_eq_of_debugOff`: `Debug.Off` forces `EDSCR.HDE = 0#1`.
* `EdscrHdeEq s1 s2` and `EdscrHdeIndep` / `EdscrHdeIndepOn` combinators + `eh_step` tactic.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

/-! ## `WalkRegsEqHDE` and `Debug.Off` HDE equality -/

/-- Whether `EDSCR.STATUS` (bits [5:0]) encodes a non-halted PE state (1 or 2). -/
def edscrNonHalted (v : BitVec 32) : Bool :=
  (_get_EDSCR_Type_STATUS v == 0b000001#6) || (_get_EDSCR_Type_STATUS v == 0b000010#6)

/-- `WalkRegsEq` minus full `_EDSCR` equality, keeping `EDSCR.HDE` (bit 14) and
`edscrNonHalted` (bits [5:0] ∈ {1, 2}) equal — the exact `_EDSCR` facts read by the EL0 walk. -/
def WalkRegsEqHDE (r1 r2 : Regs) : Prop :=
  WalkRegsEq r1 (Register._EDSCR.set (Register._EDSCR.get r1) r2) ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get r1) = _get_EDSCR_Type_HDE (Register._EDSCR.get r2) ∧
  edscrNonHalted (Register._EDSCR.get r1) = edscrNonHalted (Register._EDSCR.get r2)

private theorem regMap_set_self_eh {K : Type} [DecidableEq K] {V : Type} (m : RegMap K V) (k : K) :
    m.set k (m k) = m := by
  funext k'; simp only [RegMap.set]; split
  · subst_vars; rfl
  · rfl

theorem walkRegsEqHDE_of_walkRegsEq {r1 r2 : Regs} (h : WalkRegsEq r1 r2) :
    WalkRegsEqHDE r1 r2 := by
  have he : Register._EDSCR.get r1 = Register._EDSCR.get r2 := h.b32 ._EDSCR rfl
  refine ⟨?_, congrArg _get_EDSCR_Type_HDE he, congrArg edscrNonHalted he⟩
  have hset : Register._EDSCR.set (Register._EDSCR.get r1) r2 = r2 := by
    rw [he]
    cases r2; simp [Register._EDSCR, Regs.ref_BitVec_32, regMap_set_self_eh]
  rw [hset]; exact h

theorem walkRegsEqHDE_refl (r : Regs) : WalkRegsEqHDE r r :=
  walkRegsEqHDE_of_walkRegsEq (walkRegsEq_refl r)

theorem walkRegsEqHDE_symm {r1 r2 : Regs} (h : WalkRegsEqHDE r1 r2) :
    WalkRegsEqHDE r2 r1 := by
  rcases h with ⟨hw, hhde, hnh⟩
  refine ⟨⟨hw.pstate.symm, hw.feat.symm, hw.variant.symm, hw.tstate.symm,
    fun r hr => (hw.b64 r hr).symm, fun r hr => (hw.b128 r hr).symm,
    ?_, fun r hr => (hw.b2 r hr).symm, fun r hr => (hw.bInt r hr).symm,
    fun r hr => (hw.bBool r hr).symm, fun r hr => (hw.bVecBool32 r hr).symm,
    fun r hr => (hw.bOptIrq r hr).symm, fun r hr => (hw.bSignal r hr).symm⟩, hhde.symm, hnh.symm⟩
  intro r hr
  by_cases he : r = ._EDSCR
  · subst he; simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]
  · have h1 := (hw.b32 r hr).symm
    simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, he] using h1

theorem walkRegsEqHDE_set_btype {r1 r2 : Regs} (h : WalkRegsEqHDE r1 r2) (b : Bool) :
    WalkRegsEqHDE (Register.BTypeCompatible.set b r1) (Register.BTypeCompatible.set b r2) :=
  ⟨walkRegsEq_set_btype h.1 b, h.2.1, h.2.2⟩

theorem walkRegsEqHDE_set_step {r1 r2 : Regs} (h : WalkRegsEqHDE r1 r2) (b : Bool) :
    WalkRegsEqHDE (Register.__InstructionStep.set b r1) (Register.__InstructionStep.set b r2) :=
  ⟨walkRegsEq_set_step h.1 b, h.2.1, h.2.2⟩

theorem walkRegsEqHDE_set_igp {r1 r2 : Regs} (h : WalkRegsEqHDE r1 r2) (b : Bool) :
    WalkRegsEqHDE (Register.InGuardedPage.set b r1) (Register.InGuardedPage.set b r2) :=
  ⟨walkRegsEq_set_igp h.1 b, h.2.1, h.2.2⟩

theorem walkRegsEqHDE_fetchInstrRegs {r1 r2 : Regs} (h : WalkRegsEqHDE r1 r2)
    (gp : Option Bool) :
    WalkRegsEqHDE (fetchInstrRegs r1 gp) (fetchInstrRegs r2 gp) := by
  unfold fetchInstrRegs
  cases gp with
  | none => exact walkRegsEqHDE_set_step (walkRegsEqHDE_set_btype h false) false
  | some b =>
    exact walkRegsEqHDE_set_igp (walkRegsEqHDE_set_step (walkRegsEqHDE_set_btype h false) false) b

/-- `Debug.Off s` implies `_get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1`. -/
theorem edscr_hde_zero_of_debugOff {s : State} (h : IsaWitness.Std.Debug.Off s) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  obtain ⟨w, hans, hhde, _⟩ := h.noHalt.edscr
  obtain ⟨u, hrun, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at hrun
  cases hrun
  have hf := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s.regs)
    (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)).1
  simp only [IsaWitness.Std.Exception.edscrB] at hf hhde
  rw [hf] at hhde; exact hhde

/-- Two `Debug.Off` states have equal `EDSCR.HDE` (both `0#1`). -/
theorem edscr_hde_eq_of_debugOff {s s' : State}
    (h : IsaWitness.Std.Debug.Off s) (h' : IsaWitness.Std.Debug.Off s') :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get s'.regs) :=
  (edscr_hde_zero_of_debugOff h).trans (edscr_hde_zero_of_debugOff h').symm

/-- `Debug.Off s` implies `edscrNonHalted (Register._EDSCR.get s.regs) = true`. -/
theorem edscr_nonHalted_of_debugOff {s : State} (h : IsaWitness.Std.Debug.Off s) :
    edscrNonHalted (Register._EDSCR.get s.regs) = true := by
  obtain ⟨w, hans, _, _, hst⟩ := h.noHalt.edscr
  obtain ⟨u, hrun, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at hrun
  cases hrun
  have hf := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s.regs)
    (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)).2.2
  simp only [IsaWitness.Std.Exception.edscrB] at hf hst
  rw [hf] at hst
  rcases hst with h1 | h2
  · simp only [edscrNonHalted, h1]; rfl
  · simp only [edscrNonHalted, h2]; rfl

/-- Two `Debug.Off` states have equal `edscrNonHalted` (both `true`). -/
theorem edscr_nonHalted_eq_of_debugOff {s s' : State}
    (h : IsaWitness.Std.Debug.Off s) (h' : IsaWitness.Std.Debug.Off s') :
    edscrNonHalted (Register._EDSCR.get s.regs) =
      edscrNonHalted (Register._EDSCR.get s'.regs) :=
  (edscr_nonHalted_of_debugOff h).trans (edscr_nonHalted_of_debugOff h').symm

/-- Non-vacuity witness (D2049): setting `EDSCR.PipeAdv` preserves `WalkRegsEqHDE`
even when `_EDSCR` differs (`PipeAdv = 0#1` vs `1#1`). -/
theorem walkRegsEqHDE_set_pipeAdv (r : Regs) (b : BitVec 1) :
    WalkRegsEqHDE r (Register._EDSCR.set
      (_update_EDSCR_Type_PipeAdv (Register._EDSCR.get r) b) r) := by
  refine ⟨?_, ?_, ?_⟩
  · have hset : Register._EDSCR.set (Register._EDSCR.get r)
        (Register._EDSCR.set (_update_EDSCR_Type_PipeAdv (Register._EDSCR.get r) b) r) = r := by
      cases r; simp [Register._EDSCR, Regs.ref_BitVec_32]
      funext k; by_cases hk : k = ._EDSCR <;> simp [hk, RegMap.set]
    rw [hset]; exact walkRegsEq_refl r
  · simp only [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ↓reduceIte]
    unfold _get_EDSCR_Type_HDE _update_EDSCR_Type_PipeAdv Sail.BitVec.extractLsb
      Sail.BitVec.updateSubrange BitVec.updateSubrange'
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · simp only [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ↓reduceIte]
    suffices _get_EDSCR_Type_STATUS (r.bank_BitVec_32 ._EDSCR) =
        _get_EDSCR_Type_STATUS (_update_EDSCR_Type_PipeAdv (r.bank_BitVec_32 ._EDSCR) b) by
      unfold edscrNonHalted; rw [this]
    unfold _get_EDSCR_Type_STATUS _update_EDSCR_Type_PipeAdv Sail.BitVec.extractLsb
      Sail.BitVec.updateSubrange BitVec.updateSubrange'
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi6 : i < 6 := hi
    have hlt25 : ¬(25 ≤ i) := by omega
    have hmask : (4261412863#32).getLsbD i = true := by
      match i, hi6 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    simp [hi6, hlt25, hmask]

/-! ## `EdscrHdeEq` and `EdscrHdeIndep` combinators -/

/-- Two states agree on everything except possibly non-`HDE` bits of `Register._EDSCR`. -/
def EdscrHdeEq (s1 s2 : State) : Prop :=
  s2 = { s1 with regs := Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs } ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) =
    _get_EDSCR_Type_HDE (Register._EDSCR.get s2.regs) ∧
  edscrNonHalted (Register._EDSCR.get s1.regs) =
    edscrNonHalted (Register._EDSCR.get s2.regs)

theorem edscrHdeEq_symm {s1 s2 : State} (h : EdscrHdeEq s1 s2) : EdscrHdeEq s2 s1 := by
  refine ⟨?_, h.2.1.symm, h.2.2.symm⟩
  rw [h.1]
  cases s1 with | mk r1 cs oc m tg cc so ev =>
    congr 1
    cases r1 with | mk =>
      simp only [Register._EDSCR, Regs.ref_BitVec_32]
      congr 1
      funext k
      by_cases hk : k = ._EDSCR <;> simp [hk, RegMap.set]

/-- `m` is invariant under arbitrary changes to non-`HDE` bits of `Register._EDSCR` on `scope`. -/
structure EdscrHdeIndepOn (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  run : ∀ s1 s2 a t1, scope s1 → EdscrHdeEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ EdscrHdeEq t1 t2

abbrev EdscrHdeIndep {α : Type} (m : SailM α) : Prop :=
  EdscrHdeIndepOn (fun _ => True) m

def EdscrHdeIndepE {ε α : Type} (m : SailME ε α) : Prop :=
  EdscrHdeIndep (ExceptT.run m)

theorem ehToOn {scope : State → Prop} {α : Type} {m : SailM α}
    (h : EdscrHdeIndep m) : EdscrHdeIndepOn scope m :=
  ⟨fun s1 s2 a t1 _ hs hr => h.run s1 s2 a t1 trivial hs hr⟩

theorem ehPure {α : Type} (a : α) : EdscrHdeIndep (pure a : SailM α) :=
  ⟨fun _ s2 _ _ _ hs hr => by cases hr; exact ⟨s2, rfl, hs⟩⟩

theorem ehThrow {α : Type} (e : Sail.Error exception) : EdscrHdeIndep (throw e : SailM α) :=
  ⟨fun _ _ _ _ _ _ hr => by cases hr⟩

theorem ehAssert (b : Bool) (msg : String) : EdscrHdeIndep (ArmFull.assert b msg : SailM Unit) := by
  cases b
  · exact ehThrow (.Assertion msg)
  · exact ehPure ()

theorem ehBind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EdscrHdeIndep m) (hk : ∀ a, EdscrHdeIndep (k a)) : EdscrHdeIndep (m >>= k) := by
  refine ⟨fun s1 s2 b t1 _ hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 a u1 trivial hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a).run u1 u2 b t1 trivial hsu h2
  exact ⟨t2, by simp only [Bind.bind, EStateM.bind, hu2, ht2], hst⟩

theorem ehBindOn {scope : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EdscrHdeIndepOn scope m) (hkeep : KeepsScope scope m)
    (hk : ∀ a, EdscrHdeIndepOn scope (k a)) : EdscrHdeIndepOn scope (m >>= k) := by
  refine ⟨fun s1 s2 b t1 hsc hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 a u1 hsc hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a).run u1 u2 b t1 (hkeep hsc h1) hsu h2
  exact ⟨t2, by simp only [Bind.bind, EStateM.bind, hu2, ht2], hst⟩

theorem ehBindOnWhen {scope : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    {reachable : α → Prop}
    (proj : ∀ {s t : State} {a : α}, scope s → m s = .ok a t → reachable a ∧ scope t)
    (hm : EdscrHdeIndepOn scope m) (hk : ∀ a, reachable a → EdscrHdeIndepOn scope (k a)) :
    EdscrHdeIndepOn scope (m >>= k) := by
  refine ⟨fun s1 s2 b t1 hsc hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨hrch, hsc'⟩ := proj hsc h1
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 a u1 hsc hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a hrch).run u1 u2 b t1 hsc' hsu h2
  exact ⟨t2, by simp only [Bind.bind, EStateM.bind, hu2, ht2], hst⟩

theorem ehPureE {ε α : Type} (a : α) : EdscrHdeIndepE (pure a : SailME ε α) := ehPure (Except.ok a)
theorem ehEarly {ε α : Type} (e : ε) : EdscrHdeIndepE (ArmFull.SailME.throw e : SailME ε α) :=
  ehPure (Except.error (.inr e : Sail.Error exception ⊕ ε))
theorem ehLiftE {ε α : Type} {m : SailM α} (h : EdscrHdeIndep m) :
    EdscrHdeIndepE (liftM m : SailME ε α) := by
  have eq : ExceptT.run (liftM m : SailME ε α) = (m >>= fun a => pure (Except.ok a)) := by
    funext s
    simp only [ExceptT.run, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  change EdscrHdeIndep (ExceptT.run (liftM m : SailME ε α))
  rw [eq]; exact ehBind h (fun _ => ehPure _)
theorem ehBindE {ε α β : Type} {m : SailME ε α} {k : α → SailME ε β}
    (hm : EdscrHdeIndepE m) (hk : ∀ a, EdscrHdeIndepE (k a)) : EdscrHdeIndepE (m >>= k) := by
  change EdscrHdeIndep (ExceptT.run m >>= ExceptT.bindCont k)
  refine ehBind hm fun r => ?_
  cases r with
  | error e => exact ehPure (Except.error e)
  | ok a => exact hk a
theorem ehExceptCont {ε α β : Type} (next : α → SailME ε β)
    (result : Except (Sail.Error exception ⊕ ε) α) (h : ∀ a, EdscrHdeIndepE (next a)) :
    EdscrHdeIndep (ExceptT.bindCont next result) := by
  cases result with
  | error e => exact ehPure (Except.error e)
  | ok a => exact h a
theorem ehRunE {α : Type} {m : SailME α α} (h : EdscrHdeIndepE m) :
    EdscrHdeIndep (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  refine ehBind h fun r => ?_
  cases r with
  | ok a => exact ehPure a
  | error e =>
    cases e with
    | inl err => exact ehThrow err
    | inr a => exact ehPure a
theorem ehMap {α β : Type} (f : α → β) {m : SailM α} (h : EdscrHdeIndep m) :
    EdscrHdeIndep (f <$> m) := by
  have eq : (f <$> m) = (m >>= fun a => pure (f a)) := by
    funext s; simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  rw [eq]; exact ehBind h (fun _ => ehPure _)
theorem ehMapE {ε α β : Type} (f : α → β) {m : SailME ε α} (h : EdscrHdeIndepE m) :
    EdscrHdeIndepE (f <$> m) := by
  change EdscrHdeIndep (ExceptT.run (f <$> m : SailME ε β))
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  rw [eq]; exact ehBind h (fun a => ehPure (a.map f))
theorem ehIte {α : Type} (p : Prop) [Decidable p] {a b : SailM α}
    (ha : p → EdscrHdeIndep a) (hb : ¬p → EdscrHdeIndep b) :
    EdscrHdeIndep (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]
theorem ehIteE {ε α : Type} (p : Prop) [Decidable p] {a b : SailME ε α}
    (ha : p → EdscrHdeIndepE a) (hb : ¬p → EdscrHdeIndepE b) :
    EdscrHdeIndepE (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]

private theorem edscr_get_set (v : BitVec 32) (r : Regs) :
    Register._EDSCR.get (Register._EDSCR.set v r) = v := by
  simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set]

private theorem edscrHdeEq_sameRegs {s1 s2 t1 t2 : State} (hs : EdscrHdeEq s1 s2)
    (h1 : t1.regs = s1.regs) (h2 : t2.regs = s2.regs)
    (hrest : { t1 with regs := t2.regs } = t2) : EdscrHdeEq t1 t2 := by
  refine ⟨?_, by rw [h1, h2]; exact hs.2.1, by rw [h1, h2]; exact hs.2.2⟩
  have hreg : t2.regs = Register._EDSCR.set (Register._EDSCR.get t2.regs) t1.regs := by
    rw [h1, h2]; exact congrArg SequentialState.regs hs.1
  rw [← hrest]; congr 1

theorem ehLogEvent (ev : Event) : EdscrHdeIndep (PreSail.logEvent ev : SailM Unit) :=
  ⟨fun s1 s2 _ _ _ hs hr => by
    cases hr
    exact ⟨{ s2 with events := s2.events.push ev }, rfl,
      edscrHdeEq_sameRegs hs rfl rfl (by rw [hs.1])⟩⟩

theorem ehOccLabel (site : Nat) : EdscrHdeIndep (PreSail.occLabel site : SailM _) :=
  ⟨fun s1 s2 _ _ _ hs hr => by
    cases hr
    have hocc : s2.choiceOcc = s1.choiceOcc := by rw [hs.1]
    refine ⟨{ s2 with choiceOcc := s2.choiceOcc.insert site (s2.choiceOcc.getD site 0 + 1) }, ?_,
      edscrHdeEq_sameRegs hs rfl rfl (by rw [hs.1])⟩
    change EStateM.Result.ok (ChoiceLabel.occ site (s2.choiceOcc.getD site 0))
      { s2 with choiceOcc := s2.choiceOcc.insert site (s2.choiceOcc.getD site 0 + 1) } = _
    rw [hocc]⟩

theorem ehChooseAt (p : Sail.Primitive) (l : ChoiceLabel) :
    EdscrHdeIndep (PreSail.chooseAt p l : SailM _) :=
  ⟨fun s1 s2 _ _ _ hs hr => by
    cases hr
    have hcs : s2.choiceState = s1.choiceState := by rw [hs.1]
    refine ⟨s2, ?_, hs⟩
    change EStateM.Result.ok (oracleChoiceSource.chooseAt p l s2.choiceState) s2 = _
    rw [hcs]⟩

theorem ehChoose (p : Sail.Primitive) : EdscrHdeIndep (PreSail.choose p : SailM _) :=
  ⟨fun s1 s2 _ _ _ hs hr => by
    cases hr
    have hcs : s2.choiceState = s1.choiceState := by rw [hs.1]
    refine ⟨{ s2 with choiceState := oracleChoiceSource.nextState p s2.choiceState }, ?_,
      edscrHdeEq_sameRegs hs rfl rfl (by rw [hs.1])⟩
    change EStateM.Result.ok (oracleChoiceSource.choose p s2.choiceState)
      { s2 with choiceState := oracleChoiceSource.nextState p s2.choiceState } = _
    rw [hcs]⟩

theorem ehPick {α : Type} (label : ChoiceLabel) (choices : List α) :
    EdscrHdeIndep (PreSail.internal_pick_at label choices : SailM α) := by
  cases choices with
  | nil => exact ehThrow .Unreachable
  | cons _ rest => exact ehBind (ehChooseAt (.fin rest.length) label) (fun _ => ehPure _)

theorem ehRange (label : ChoiceLabel) (low high : Int) :
    EdscrHdeIndep (PreSail.undefined_range_at label low high : SailM Int) := by
  unfold PreSail.undefined_range_at
  split
  · exact ehBind (ehChooseAt (.fin (high - low).toNat) label) (fun _ => ehPure _)
  · exact ehThrow .Unreachable

theorem ehReadByte (addr : Nat) : EdscrHdeIndep (PreSail.readByte addr : SailM (BitVec 8)) :=
  ⟨fun s1 s2 b t1 _ hs hr => by
    have hmem : s2.mem = s1.mem := by rw [hs.1]
    simp only [PreSail.readByte, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, Pure.pure, throw, throwThe, MonadExceptOf.throw] at hr ⊢
    cases h : s1.mem.get? addr with
    | none => rw [h] at hr; cases hr
    | some v =>
      rw [h] at hr; cases hr
      exact ⟨s2, by rw [hmem, h]; rfl, hs⟩⟩

private theorem ehWriteByte (addr : Nat) (b : BitVec 8) :
    EdscrHdeIndep (PreSail.writeByte addr b : SailM Unit) :=
  ⟨fun s1 s2 _ _ _ hs hr => by
    simp only [PreSail.writeByte, modify] at hr ⊢; cases hr
    exact ⟨{ s2 with mem := s2.mem.insert addr b }, rfl,
      edscrHdeEq_sameRegs hs rfl rfl (by rw [hs.1])⟩⟩

private theorem ehListForM {α : Type} (xs : List α) (f : α → SailM Unit)
    (hf : ∀ x ∈ xs, EdscrHdeIndep (f x)) : EdscrHdeIndep (xs.forM f) := by
  induction xs with
  | nil => exact ehPure ()
  | cons x rest ih =>
    exact ehBind (hf x (List.Mem.head rest)) fun _ =>
      ih (fun y hy => hf y (List.Mem.tail x hy))

private theorem ehReadBytes : ∀ (n : Nat) (addr : Nat),
    EdscrHdeIndep (PreSail.readBytes n addr : SailM _)
  | 0, _ => ehPure _
  | 1, addr => ehBind (ehReadByte addr) fun _ => ehPure _
  | n + 2, addr =>
    ehBind (ehReadByte addr) fun _ =>
      ehBind (ehReadBytes (n + 1) (addr + 1)) fun _ => ehPure _

theorem ehMemRead {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) ArmFull.arm_acc_type) :
    EdscrHdeIndep (PreSail.sail_mem_read req : SailM _) := by
  unfold PreSail.sail_mem_read
  exact ehBind (ehLogEvent _) fun _ => ehBind (ehReadBytes n req.pa.toNat) fun _ => ehPure _

theorem ehMemWrite {n : Nat}
    (req : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) ArmFull.arm_acc_type) :
    EdscrHdeIndep (PreSail.sail_mem_write req : SailM _) := by
  unfold PreSail.sail_mem_write
  refine ehBind (ehLogEvent _) fun _ => ?_
  cases req.value with
  | none => exact ehBind (ehPure true) fun _ => ehPure _
  | some v =>
    unfold PreSail.writeBytes
    exact ehBind (ehBind (ehListForM _ _ fun x _ => ehWriteByte x.1 x.2) fun _ => ehPure true)
      fun _ => ehPure _

theorem ehFeature (f : Feature) : EdscrHdeIndep (IsFeatureImplemented f) := by
  refine ⟨fun s1 s2 a t1 _ hs hr => ?_⟩
  rw [IsaWitness.Std.feature_run] at hr; cases hr
  have hfeat : s2.regs.FeatureImpl = s1.regs.FeatureImpl := by rw [hs.1]; rfl
  refine ⟨s2, ?_, hs⟩
  rw [IsaWitness.Std.feature_run, featureAt, hfeat]; rfl

theorem ehPreRegRead {α : Type} (r : RegisterRef Regs α)
    (h : ∀ v regs, r.get (Register._EDSCR.set v regs) = r.get regs) :
    EdscrHdeIndep (PreSail.readReg r : SailM α) := by
  refine ⟨fun s1 s2 a t1 _ hs hr => ?_⟩
  change EStateM.Result.ok (r.get s1.regs) s1 = .ok a t1 at hr
  cases hr
  refine ⟨s2, ?_, hs⟩
  change EStateM.Result.ok (r.get s2.regs) s2 = .ok (r.get s1.regs) s2
  congr 1
  have hreg : s2.regs = Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs.1
  rw [hreg, h]

theorem ehRegRead {α : Type} (r : RegisterRef Regs α)
    (h : ∀ v regs, r.get (Register._EDSCR.set v regs) = r.get regs) :
    EdscrHdeIndep (ArmFull.readReg r) :=
  ehPreRegRead r h

theorem ehRegWrite {α : Type} (r : RegisterRef Regs α) (x : α)
    (hcomm : ∀ v regs, r.set x (Register._EDSCR.set v regs) = Register._EDSCR.set v (r.set x regs))
    (hget : ∀ regs, Register._EDSCR.get (r.set x regs) = Register._EDSCR.get regs) :
    EdscrHdeIndep (ArmFull.writeReg r x) := by
  refine ⟨fun s1 s2 a t1 _ hs hr => ?_⟩
  change EStateM.Result.ok () { s1 with regs := r.set x s1.regs } = .ok a t1 at hr
  cases hr
  refine ⟨{ s2 with regs := r.set x s2.regs }, rfl, ?_, ?_, ?_⟩
  · have h1 := hs.1
    generalize Register._EDSCR.get s2.regs = v at h1
    subst h1
    congr 1
    simp only [hcomm, edscr_get_set]
  · simp only [hget, hs.2.1]
  · simp only [hget, hs.2.2]

theorem ehUnknownBit (l : ChoiceLabel) :
    EdscrHdeIndep (PreSail.undefined_bit_at l () : SailM _) := ehChooseAt .bit l
theorem ehUnknownBool (l : ChoiceLabel) :
    EdscrHdeIndep (PreSail.undefined_bool_at l () : SailM _) := ehChooseAt .bool l
theorem ehUnknownInt (l : ChoiceLabel) :
    EdscrHdeIndep (PreSail.undefined_int_at l () : SailM _) := ehChooseAt .int l
theorem ehUnknownNat (l : ChoiceLabel) :
    EdscrHdeIndep (PreSail.undefined_nat_at l () : SailM _) := ehChooseAt .nat l
theorem ehUnknownVector (l : ChoiceLabel) (n : Nat) :
    EdscrHdeIndep (PreSail.undefined_bitvector_at l n : SailM _) := ehChooseAt (.bitvector n) l

theorem ehPstateLift {ε α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, EdscrHdeIndep (k p)) :
    EdscrHdeIndep (fun s => (liftM (k (Register.PSTATE.get s.regs)) : SailME ε α) s) := by
  refine ⟨fun s1 s2 a t1 _ hs hr => ?_⟩
  have hp : Register.PSTATE.get s1.regs = Register.PSTATE.get s2.regs := by
    rw [congrArg SequentialState.regs hs.1]; rfl
  rw [← hp]
  exact (ehLiftE (hk (Register.PSTATE.get s1.regs))).run s1 s2 a t1 trivial hs hr

theorem runVal_eq_of_edscrHdeIndep {α : Type} {m : SailM α} (hm : EdscrHdeIndep m)
    {s1 s2 : State} (hs : EdscrHdeEq s1 s2) : runVal m s1 = runVal m s2 := by
  unfold runVal
  cases h1 : m s1 with
  | ok v t1 =>
    obtain ⟨t2, h2, _⟩ := hm.run s1 s2 v t1 trivial hs h1; rw [h2]
  | error _ _ =>
    cases h2 : m s2 with
    | ok v t2 =>
      obtain ⟨t1', h1', _⟩ := hm.run s2 s1 v t2 trivial (edscrHdeEq_symm hs) h2
      rw [h1] at h1'; cases h1'
    | error _ _ => rfl

private theorem not_edscr_in_ctrl :
    Loc.bBitVec_32 ._EDSCR ∉ IsaWitness.Std.ArchFacts.translationControlLocs := by decide

private theorem not_vlow_in_ctrl_eh :
    ∀ i : Fin 32, Loc.vlow i ∉ IsaWitness.Std.ArchFacts.translationControlLocs := by decide

theorem cfgAt_edscrHdeEq {s1 s2 : State} (hs : EdscrHdeEq s1 s2) (va : BitVec 64) :
    cfgAt s1 va = cfgAt s2 va := by
  have h1 := hs.1
  generalize Register._EDSCR.get s2.regs = v at h1
  subst h1
  refine (IsaWitness.Std.ArchFacts.cfgAtControlLocal s1 _ va fun l hl => ?_).symm
  have hne : l ≠ Loc.bBitVec_32 ._EDSCR := fun e => not_edscr_in_ctrl (e ▸ hl)
  cases l with
  | bBitVec_32 k =>
    have hk : k ≠ ._EDSCR := fun e => hne (congrArg Loc.bBitVec_32 e)
    have hmap : (s1.regs.bank_BitVec_32.set ._EDSCR v).set k (s1.regs.bank_BitVec_32 k) =
        s1.regs.bank_BitVec_32.set ._EDSCR v := by
      funext k'; simp only [RegMap.set]
      by_cases h1 : k' = k
      · subst h1; simp [hk]
      · simp [h1]
    simp only [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, hmap]
  | field f =>
    cases f <;> simp [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32]
  | pstate f =>
    cases f <;> simp [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, PField.set, PField.get]
  | vlow i =>
    exact False.elim (not_vlow_in_ctrl_eh i hl)
  | _ =>
    simp [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, regMap_set_self_eh]

macro "eh_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known_i EdscrHdeLeaf
  | (ev_head ExceptT.bindCont; refine ehExceptCont _ _ ?_)
  | (ev_head run Bind.bind; refine ehBindE ?_ (fun _ => ?_))
  | (ev_head Bind.bind; refine ehBind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine ehRunE ?_)
  | (ev_head run ArmFull.SailME.throw; exact ehEarly _)
  | (ev_head run liftM; refine ehLiftE ?_)
  | (ev_head Functor.map; refine ehMap _ ?_)
  | (ev_head run Functor.map; refine ehMapE _ ?_)
  | (ev_head ite; refine ehIte _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head run ite; refine ehIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact ehPureE _
  | exact ehPure _
  | exact ehLogEvent _
  | exact ehOccLabel _
  | exact ehUnknownBit _
  | exact ehUnknownBool _
  | exact ehUnknownInt _
  | exact ehUnknownNat _
  | exact ehUnknownVector _ _
  | exact ehChooseAt _ _
  | exact ehChoose _
  | exact ehPick _ _
  | exact ehRange _ _ _
  | exact ehMemRead _
  | exact ehMemWrite _
  | exact ehAssert _ _
  | exact ehThrow _
  | exact ehFeature _
  | exact ehRegRead _ (fun _ _ => rfl)
  | exact ehPreRegRead _ (fun _ _ => rfl)
  | exact ehRegRead _ (fun _ _ => by simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set])
  | exact ehPreRegRead _ (fun _ _ => by simp [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set])
  | exact ehRegWrite _ _ (fun _ _ => rfl) (fun _ => rfl)
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
