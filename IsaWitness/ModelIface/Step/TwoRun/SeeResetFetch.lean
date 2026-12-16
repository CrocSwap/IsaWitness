/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.FetchPair
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

/-!
# `ModelIface.Step.TwoRun.SeeResetFetch`: `SEE`-independence of fetch-readiness queries (CT0 O3)

Proves that changing only `Register.SEE` (in particular `seeReset`, `Register.SEE.set (-1)`)
leaves `cfgAt`, `ifetchAcc`, and `InScope` unchanged.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.SeeIndep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

/-- Two states agree on everything except possibly `Register.SEE`. -/
def SeeEq (s1 s2 : State) : Prop :=
  s2 = { s1 with regs := Register.SEE.set (Register.SEE.get s2.regs) s1.regs }

theorem seeEq_symm {s1 s2 : State} (h : SeeEq s1 s2) : SeeEq s2 s1 := by
  rw [h]
  cases s1 with | mk r1 cs oc m tg cc so ev =>
    congr 1
    cases r1 with | mk =>
      simp only [Register.SEE, Regs.ref_Int]
      congr 1
      funext k
      by_cases hk : k = .SEE <;> simp [hk, RegMap.set]

theorem seeEq_seeReset (s : State) : SeeEq s { s with regs := Register.SEE.set (-1) s.regs } := by
  unfold SeeEq
  simp [Register.SEE, Regs.ref_Int, RegMap.set]

/-- `m` is invariant under arbitrary changes to `Register.SEE`. -/
structure SeeIndep {α : Type} (m : SailM α) : Prop where
  run : ∀ s1 s2 a t1, SeeEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ SeeEq t1 t2

def SeeIndepE {ε α : Type} (m : SailME ε α) : Prop :=
  SeeIndep (ExceptT.run m)

theorem siPure {α : Type} (a : α) : SeeIndep (pure a : SailM α) :=
  ⟨fun _ s2 _ _ hs hr => by cases hr; exact ⟨s2, rfl, hs⟩⟩

theorem siThrow {α : Type} (e : Sail.Error exception) : SeeIndep (throw e : SailM α) :=
  ⟨fun _ _ _ _ _ hr => by cases hr⟩

theorem siAssert (b : Bool) (msg : String) : SeeIndep (ArmFull.assert b msg : SailM Unit) := by
  cases b
  · exact siThrow (.Assertion msg)
  · exact siPure ()

theorem siBind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : SeeIndep m) (hk : ∀ a, SeeIndep (k a)) : SeeIndep (m >>= k) := by
  refine ⟨fun s1 s2 b t1 hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 a u1 hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a).run u1 u2 b t1 hsu h2
  exact ⟨t2, by simp only [Bind.bind, EStateM.bind, hu2, ht2], hst⟩

theorem siPureE {ε α : Type} (a : α) : SeeIndepE (pure a : SailME ε α) := siPure (Except.ok a)
theorem siEarly {ε α : Type} (e : ε) : SeeIndepE (ArmFull.SailME.throw e : SailME ε α) :=
  siPure (Except.error (.inr e : Sail.Error exception ⊕ ε))
theorem siLiftE {ε α : Type} {m : SailM α} (h : SeeIndep m) :
    SeeIndepE (liftM m : SailME ε α) := by
  have eq : ExceptT.run (liftM m : SailME ε α) = (m >>= fun a => pure (Except.ok a)) := by
    funext s
    simp only [ExceptT.run, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  change SeeIndep (ExceptT.run (liftM m : SailME ε α))
  rw [eq]
  exact siBind h (fun _ => siPure _)
theorem siBindE {ε α β : Type} {m : SailME ε α} {k : α → SailME ε β}
    (hm : SeeIndepE m) (hk : ∀ a, SeeIndepE (k a)) : SeeIndepE (m >>= k) := by
  change SeeIndep (ExceptT.run m >>= ExceptT.bindCont k)
  refine siBind hm fun r => ?_
  cases r with
  | error e => exact siPure (Except.error e)
  | ok a => exact hk a
theorem siExceptCont {ε α β : Type} (next : α → SailME ε β)
    (result : Except (Sail.Error exception ⊕ ε) α) (h : ∀ a, SeeIndepE (next a)) :
    SeeIndep (ExceptT.bindCont next result) := by
  cases result with
  | error e => exact siPure (Except.error e)
  | ok a => exact h a
theorem siRunE {α : Type} {m : SailME α α} (h : SeeIndepE m) :
    SeeIndep (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  refine siBind h fun r => ?_
  cases r with
  | ok a => exact siPure a
  | error e =>
    cases e with
    | inl err => exact siThrow err
    | inr a => exact siPure a
theorem siMap {α β : Type} (f : α → β) {m : SailM α} (h : SeeIndep m) : SeeIndep (f <$> m) := by
  have eq : (f <$> m) = (m >>= fun a => pure (f a)) := by
    funext s; simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  rw [eq]; exact siBind h (fun _ => siPure _)
theorem siMapE {ε α β : Type} (f : α → β) {m : SailME ε α} (h : SeeIndepE m) :
    SeeIndepE (f <$> m) := by
  change SeeIndep (ExceptT.run (f <$> m : SailME ε β))
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  rw [eq]; exact siBind h (fun a => siPure (a.map f))
theorem siIte {α : Type} (p : Prop) [Decidable p] {a b : SailM α}
    (ha : p → SeeIndep a) (hb : ¬p → SeeIndep b) : SeeIndep (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]
theorem siIteE {ε α : Type} (p : Prop) [Decidable p] {a b : SailME ε α}
    (ha : p → SeeIndepE a) (hb : ¬p → SeeIndepE b) : SeeIndepE (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]

theorem siOccLabel (site : Nat) : SeeIndep (PreSail.occLabel site : SailM _) :=
  ⟨fun s1 s2 _ _ hs hr => by
    cases hr; rw [hs]; exact ⟨_, rfl, by simp [SeeEq, Register.SEE, Regs.ref_Int, RegMap.set]⟩⟩

theorem siChooseAt (p : Sail.Primitive) (l : ChoiceLabel) :
    SeeIndep (PreSail.chooseAt p l : SailM _) :=
  ⟨fun s1 s2 _ _ hs hr => by
    cases hr; rw [hs]; exact ⟨_, rfl, by simp [SeeEq, Register.SEE, Regs.ref_Int, RegMap.set]⟩⟩

theorem siChoose (p : Sail.Primitive) : SeeIndep (PreSail.choose p : SailM _) :=
  ⟨fun s1 s2 _ _ hs hr => by
    cases hr; rw [hs]; exact ⟨_, rfl, by simp [SeeEq, Register.SEE, Regs.ref_Int, RegMap.set]⟩⟩

theorem siPick {α : Type} (label : ChoiceLabel) (choices : List α) :
    SeeIndep (PreSail.internal_pick_at label choices : SailM α) := by
  cases choices with
  | nil => exact siThrow .Unreachable
  | cons _ rest => exact siBind (siChooseAt (.fin rest.length) label) (fun _ => siPure _)

theorem siRange (label : ChoiceLabel) (low high : Int) :
    SeeIndep (PreSail.undefined_range_at label low high : SailM Int) := by
  unfold PreSail.undefined_range_at
  split
  · exact siBind (siChooseAt (.fin (high - low).toNat) label) (fun _ => siPure _)
  · exact siThrow .Unreachable

theorem siFeature (f : Feature) : SeeIndep (IsFeatureImplemented f) := by
  refine ⟨fun s1 s2 a t1 hs hr => ?_⟩
  rw [IsaWitness.Std.feature_run] at hr; cases hr
  rw [hs]
  exact ⟨_, by rw [IsaWitness.Std.feature_run]; rfl,
    by simp [SeeEq, Register.SEE, Regs.ref_Int, RegMap.set]⟩

theorem siPreRegRead {α : Type} (r : RegisterRef Regs α)
    (h : ∀ v regs, r.get (Register.SEE.set v regs) = r.get regs) :
    SeeIndep (PreSail.readReg r : SailM α) := by
  refine ⟨fun s1 s2 a t1 hs hr => ?_⟩
  change EStateM.Result.ok (r.get s1.regs) s1 = .ok a t1 at hr
  cases hr
  refine ⟨s2, ?_, hs⟩
  change EStateM.Result.ok (r.get s2.regs) s2 = .ok (r.get s1.regs) s2
  congr 1
  have hreg : s2.regs = Register.SEE.set (Register.SEE.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs
  rw [hreg, h]

theorem siRegRead {α : Type} (r : RegisterRef Regs α)
    (h : ∀ v regs, r.get (Register.SEE.set v regs) = r.get regs) :
    SeeIndep (ArmFull.readReg r) := by
  refine ⟨fun s1 s2 a t1 hs hr => ?_⟩
  change EStateM.Result.ok (r.get s1.regs) s1 = .ok a t1 at hr
  cases hr
  refine ⟨s2, ?_, hs⟩
  change EStateM.Result.ok (r.get s2.regs) s2 = .ok (r.get s1.regs) s2
  congr 1
  have hreg : s2.regs = Register.SEE.set (Register.SEE.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs
  rw [hreg, h]

theorem siUnknownBit (l : ChoiceLabel) : SeeIndep (PreSail.undefined_bit_at l () : SailM _) :=
  siChooseAt .bit l
theorem siUnknownBool (l : ChoiceLabel) : SeeIndep (PreSail.undefined_bool_at l () : SailM _) :=
  siChooseAt .bool l
theorem siUnknownInt (l : ChoiceLabel) : SeeIndep (PreSail.undefined_int_at l () : SailM _) :=
  siChooseAt .int l
theorem siUnknownNat (l : ChoiceLabel) : SeeIndep (PreSail.undefined_nat_at l () : SailM _) :=
  siChooseAt .nat l
theorem siUnknownVector (l : ChoiceLabel) (n : Nat) :
    SeeIndep (PreSail.undefined_bitvector_at l n : SailM _) :=
  siChooseAt (.bitvector n) l

theorem siPstateLift {ε α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, SeeIndep (k p)) :
    SeeIndep (fun s => (liftM (k (Register.PSTATE.get s.regs)) : SailME ε α) s) := by
  refine ⟨fun s1 s2 a t1 hs hr => ?_⟩
  have hp : Register.PSTATE.get s1.regs = Register.PSTATE.get s2.regs := by
    rw [congrArg SequentialState.regs hs]; rfl
  rw [← hp]
  exact (siLiftE (hk (Register.PSTATE.get s1.regs))).run s1 s2 a t1 hs hr

theorem runVal_eq_of_seeIndep {α : Type} {m : SailM α} (hm : SeeIndep m)
    {s1 s2 : State} (hs : SeeEq s1 s2) : runVal m s1 = runVal m s2 := by
  unfold runVal
  cases h1 : m s1 with
  | ok v t1 =>
    obtain ⟨t2, h2, _⟩ := hm.run s1 s2 v t1 hs h1; rw [h2]
  | error _ _ =>
    cases h2 : m s2 with
    | ok v t2 =>
      obtain ⟨t1', h1', _⟩ := hm.run s2 s1 v t2 (seeEq_symm hs) h2
      rw [h1] at h1'; cases h1'
    | error _ _ => rfl

macro "si_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known_i SeeIndepLeaf
  | (ev_head ExceptT.bindCont; refine siExceptCont _ _ ?_)
  | (ev_head run Bind.bind; refine siBindE ?_ (fun _ => ?_))
  | (ev_head Bind.bind; refine siBind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine siRunE ?_)
  | (ev_head run ArmFull.SailME.throw; exact siEarly _)
  | (ev_head run liftM; refine siLiftE ?_)
  | (ev_head Functor.map; refine siMap _ ?_)
  | (ev_head run Functor.map; refine siMapE _ ?_)
  | (ev_head ite; refine siIte _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head run ite; refine siIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact siPureE _
  | exact siPure _
  | exact siOccLabel _
  | exact siUnknownBit _
  | exact siUnknownBool _
  | exact siUnknownInt _
  | exact siUnknownNat _
  | exact siUnknownVector _ _
  | exact siChooseAt _ _
  | exact siChoose _
  | exact siPick _ _
  | exact siRange _ _ _
  | exact siAssert _ _
  | exact siThrow _
  | exact siFeature _
  | exact siRegRead _ (fun _ _ => rfl)
  | exact siPreRegRead _ (fun _ _ => rfl)
  | exact siRegRead _ (fun _ _ => by simp [Register.SEE, Regs.ref_Int, RegMap.set])
  | exact siPreRegRead _ (fun _ _ => by simp [Register.SEE, Regs.ref_Int, RegMap.set])
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

end IsaWitness.ModelIface.Step.TwoRun.SeeIndep

open IsaWitness.ModelIface.Step.TwoRun.SeeIndep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView

theorem SeeIndepLeaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    SeeIndep (IsFeatureImplemented f) := siFeature f

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 51 by si_step

private theorem siImpDefSharedSMCU :
    SeeIndep (_root_.ArmFull.Functions.__IMPDEF_boolean "Shared SMCU") := by
  simp only [_root_.ArmFull.Functions.__IMPDEF_boolean, _root_.ArmFull.Functions.ImpDefBool,
    String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact siPure _

private theorem siImpDefLabelPrec :
    SeeIndep (_root_.ArmFull.Functions.__IMPDEF_boolean "MPAMSM_EL1 label precedence") := by
  simp only [_root_.ArmFull.Functions.__IMPDEF_boolean, _root_.ArmFull.Functions.ImpDefBool,
    String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact siPure _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
theorem SeeIndepLeaf.ArmFull.Functions.GenMPAMatEL (acctype : AccessType) (el : BitVec 2) :
    SeeIndep (_root_.ArmFull.Functions.GenMPAMatEL acctype el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine siRunE (siBindE ?_ (fun _ => ?_))
  · exact siBindE (siLiftE (siOccLabel 768))
      (fun label => siLiftE (siUnknownVector label 2))
  · refine siBindE (siLiftE (SeeIndepLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    si_step
    · exact siPstateLift (fun p => _root_.ArmFull.Functions.ELFromM32 p.M)
        (fun p => SeeIndepLeaf.ArmFull.Functions.ELFromM32 p.M)
    all_goals
      try exact siImpDefSharedSMCU
      try exact siImpDefLabelPrec
      si_step
      all_goals
        try exact siImpDefSharedSMCU
        try exact siImpDefLabelPrec

#scoped_call_slice ArmFull.Functions.CreateAccDescIFetch
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 80 by si_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 60 by si_step

#scoped_call_slice ArmFull.Functions.CurrentSecurityState
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 40 by si_step

#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptions
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 60 by si_step

#scoped_call_slice ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  using SeeIndep as SeeIndepLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 60 by si_step

namespace IsaWitness.ModelIface.Step.TwoRun.SeeIndep

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem regMap_set_self {K : Type} [DecidableEq K] {V : Type} (m : RegMap K V) (k : K) :
    m.set k (m k) = m := by
  funext k'; simp only [RegMap.set]; split
  · subst_vars; rfl
  · rfl

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem not_see_in_ctrl :
    Loc.bInt .SEE ∉ IsaWitness.Std.ArchFacts.translationControlLocs := by decide

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem not_vlow_in_ctrl :
    ∀ i : Fin 32, Loc.vlow i ∉ IsaWitness.Std.ArchFacts.translationControlLocs := by decide

theorem cfgAt_seeEq {s1 s2 : State} (hs : SeeEq s1 s2) (va : BitVec 64) :
    cfgAt s1 va = cfgAt s2 va := by
  unfold SeeEq at hs
  generalize Register.SEE.get s2.regs = v at hs
  subst hs
  refine (IsaWitness.Std.ArchFacts.cfgAtControlLocal s1 _ va fun l hl => ?_).symm
  have hne : l ≠ Loc.bInt .SEE := fun e => not_see_in_ctrl (e ▸ hl)
  cases l with
  | bInt k =>
    have hk : k ≠ .SEE := fun e => hne (congrArg Loc.bInt e)
    have hmap : (s1.regs.bank_Int.set .SEE v).set k (s1.regs.bank_Int k) =
        s1.regs.bank_Int.set .SEE v := by
      funext k'; simp only [RegMap.set]
      by_cases h1 : k' = k
      · subst h1; simp [hk]
      · simp [h1]
    simp only [Loc.copy, Register.SEE, Regs.ref_Int, hmap]
  | field f =>
    cases f <;> simp [Loc.copy, Register.SEE, Regs.ref_Int]
  | pstate f =>
    cases f <;> simp [Loc.copy, Register.SEE, Regs.ref_Int, PField.set, PField.get]
  | vlow i =>
    exact False.elim (not_vlow_in_ctrl i hl)
  | _ =>
    simp [Loc.copy, Register.SEE, Regs.ref_Int, regMap_set_self]

theorem ifetchAcc_seeEq {s1 s2 : State} (hs : SeeEq s1 s2) :
    ifetchAcc s1 = ifetchAcc s2 :=
  runVal_eq_of_seeIndep (SeeIndepLeaf.ArmFull.Functions.CreateAccDescIFetch ()) hs

theorem inScope_seeEq {s1 s2 : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hs : SeeEq s1 s2) (hI : InScope s1 va acc c) : InScope s2 va acc c := by
  have hreg : s2.regs = Register.SEE.set (Register.SEE.get s2.regs) s1.regs :=
    congrArg SequentialState.regs hs
  have hmem : s2.mem = s1.mem := by rw [hs]
  have hmemOf : memOf s2 = memOf s1 := by unfold memOf; rw [hmem]
  refine {
    cfg := (cfgAt_seeEq hs va).symm.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (runVal_eq_of_seeIndep
      (SeeIndepLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime acc.acctype) hs).symm.trans hI.s1on
    execEL0 := by rw [hreg]; exact hI.execEL0
    aarch64 := by rw [hreg]; exact hI.aarch64
    aa64el0 := by rw [hreg]; exact hI.aa64el0
    noA32 := by rw [hreg]; exact hI.noA32
    curSS := (runVal_eq_of_seeIndep
      (SeeIndepLeaf.ArmFull.Functions.CurrentSecurityState ()) hs).symm.trans hI.curSS
    noSPE := by rw [hreg]; exact hI.noSPE
    debugQuiet := by
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hg, hcond⟩ := hI.debugQuiet.1
        refine ⟨g, (runVal_eq_of_seeIndep
          (SeeIndepLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hs).symm.trans hg,
          ?_⟩
        rcases hcond with rfl | hmde
        · exact Or.inl rfl
        · right; rw [hreg]; exact hmde
      · exact (runVal_eq_of_seeIndep
          (SeeIndepLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) hs).symm.trans
          hI.debugQuiet.2
    descMem := by
      rw [hmem, hmemOf]; exact hI.descMem
  }

end IsaWitness.ModelIface.Step.TwoRun.SeeIndep
