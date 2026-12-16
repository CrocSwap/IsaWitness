/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.NoUserLeaves
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.NoUserTakeExc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.ErrElBase`: `ExcNonEl0` combinators and `PSTATE.EL`/`TSTATE` projection leaves
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
include hMF hSF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
open IsaWitness.Std.Kit.Core.SuccessFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false

/-- Predicate preserved across all `.ok` returns of a Sail action. -/
def OkInv {α : Type} (P : State → Prop) (m : SailM α) : Prop :=
  ∀ s v t, P s → m s = .ok v t → P t
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

omit hMF hSF in
/-- Error-path safety invariant: `P` is preserved on `.ok`, and any `Error_ExceptionTaken ()`
lands at `PSTATE.EL ≠ 0#2`. -/
def ExcNonEl0 {α : Type} (P : State → Prop) (m : SailM α) : Prop :=
  ∀ s, P s → match m s with
    | .ok _ t => P t
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2

omit hMF hSF in
/-- `ExcNonEl0` for `SailME ρ α` (checks both `EStateM.error` and `Except.error (Sum.inl _)`). -/
def ExcNonEl0E {ρ α : Type} (P : State → Prop) (m : SailME ρ α) : Prop :=
  ∀ s, P s → match ExceptT.run m s with
    | .ok (.ok _) t => P t
    | .ok (.error (.inr _)) t => P t
    | .ok (.error (.inl e)) t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2

namespace ExcNonEl0
omit hMF hSF

theorem pure_exc (P : State → Prop) {α : Type} (a : α) :
    ExcNonEl0 P (EStateM.pure a : SailM α) := by
  intro s hs; exact hs

theorem bind_exc {P : State → Prop} {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : ExcNonEl0 P m) (hf : ∀ a, ExcNonEl0 P (f a)) :
    ExcNonEl0 P (EStateM.bind m f) := by
  intro s hs
  have h1 := hm s hs
  simp only [EStateM.bind]
  cases h : m s with
  | ok a t => rw [h] at h1; exact hf a t h1
  | error e t => rw [h] at h1; exact h1

theorem map_exc {P : State → Prop} {α β : Type} {m : SailM α} (f : α → β)
    (hm : ExcNonEl0 P m) : ExcNonEl0 P (EStateM.map f m) := by
  intro s hs
  have h1 := hm s hs
  simp only [EStateM.map]
  cases h : m s with
  | ok a t => rw [h] at h1; exact h1
  | error e t => rw [h] at h1; exact h1

theorem ite_exc {P : State → Prop} {α : Type} (c : Prop) [Decidable c]
    {a b : SailM α} (ha : ExcNonEl0 P a) (hb : ExcNonEl0 P b) :
    ExcNonEl0 P (if c then a else b) := by
  split <;> assumption

theorem dite_exc {P : State → Prop} {α : Type} (c : Prop) [Decidable c]
    {a : c → SailM α} {b : ¬c → SailM α}
    (ha : ∀ h, ExcNonEl0 P (a h)) (hb : ∀ h, ExcNonEl0 P (b h)) :
    ExcNonEl0 P (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

theorem assert_exc {P : State → Prop} (c : Bool) (msg : String) :
    ExcNonEl0 P (ArmFull.assert c msg) := by
  intro s hs
  cases c
  · simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ↓reduceIte, throw]
    intro h; cases h
  · simp only [ArmFull.assert, PreSail.assert, ↓reduceIte, pure, EStateM.pure]; exact hs

theorem readReg_exc {α : Type} {P : State → Prop} (r : RegisterRef Regs α) :
    ExcNonEl0 P (readReg r : SailM α) := by
  intro s hs; exact hs

theorem of_noUser_okInv {α : Type} {P : State → Prop} {m : SailM α}
    (hnu : NoUser m) (hok : OkInv P m) : ExcNonEl0 P m := by
  intro s hs
  cases h : m s with
  | ok v t => exact hok s v t hs h
  | error e t =>
    intro he; subst he
    exact (hnu s (.Error_ExceptionTaken ()) t h).elim

theorem of_notExcTaken_okInv {α : Type} {P : State → Prop} {m : SailM α}
    (hnu : NoUserBut notExcTaken m) (hok : OkInv P m) : ExcNonEl0 P m := by
  intro s hs
  cases h : m s with
  | ok v t => exact hok s v t hs h
  | error e t =>
    intro he; subst he
    have hbad := hnu s (.Error_ExceptionTaken ()) t h
    simp [notExcTaken] at hbad

theorem of_never_exc {α : Type} {P Q : State → Prop} {m : SailM α}
    (hno : NeverReturns m) (hPQ : ∀ s, P s → Q s) (hm : ExcNonEl0 Q m) :
    ExcNonEl0 P m := by
  intro s hs
  have h1 := hm s (hPQ s hs)
  cases h : m s with
  | ok v t => exact (hno s v t h).elim
  | error e t => rw [h] at h1; exact h1

theorem pure_excE (P : State → Prop) {ρ α : Type} (a : α) :
    ExcNonEl0E P (ExceptT.pure a : SailME ρ α) := by
  intro s hs; exact hs

theorem throw_ret_excE (P : State → Prop) {ρ α : Type} (r : ρ) :
    ExcNonEl0E P (ExceptT.mk (EStateM.pure (Except.error (Sum.inr r))) : SailME ρ α) := by
  intro s hs; exact hs

theorem except_bind_exc {ρ α β : Type} {P : State → Prop}
    {m : SailME ρ α} {k : α → SailME ρ β}
    (hm : ExcNonEl0E P m) (hk : ∀ a, ExcNonEl0E P (k a)) :
    ExcNonEl0E P (ExceptT.bind m k) := by
  intro s hs
  have h1 := hm s hs
  unfold ExceptT.run at h1; unfold ExceptT.bind ExceptT.run ExceptT.mk ExceptT.bindCont
  simp only [bind, EStateM.bind]
  cases h : m s with
  | error e t => rw [h] at h1; exact h1
  | ok r t =>
    rw [h] at h1
    rcases r with (e | r) | a
    · exact h1
    · exact h1
    · exact hk a t h1

theorem except_lift_exc {ρ α : Type} {P : State → Prop} {m : SailM α}
    (hm : ExcNonEl0 P m) : ExcNonEl0E P (ExceptT.lift m : SailME ρ α) := by
  intro s hs
  have h1 := hm s hs
  unfold ExceptT.lift ExceptT.run ExceptT.mk
  simp only [Functor.map, EStateM.map]
  cases h : m s with
  | error e t => rw [h] at h1; exact h1
  | ok a t => rw [h] at h1; exact h1

theorem except_map_exc {ρ α β : Type} {P : State → Prop}
    {m : SailME ρ α} (f : α → β) (hm : ExcNonEl0E P m) :
    ExcNonEl0E P (ExceptT.map f m) := by
  intro s hs
  have h1 := hm s hs
  unfold ExceptT.run at h1; unfold ExceptT.map ExceptT.run ExceptT.mk
  simp only [bind, EStateM.bind]
  cases h : m s with
  | error e t => rw [h] at h1; exact h1
  | ok r t =>
    rw [h] at h1
    rcases r with (e | r) | a
    · exact h1
    · exact h1
    · exact h1

theorem sailME_run_exc {ρ : Type} {P : State → Prop} {m : SailME ρ ρ}
    (hm : ExcNonEl0E P m) : ExcNonEl0 P (SailME.run m) := by
  intro s hs
  have h1 := hm s hs
  unfold SailME.run PreSail.PreSailME.run
  simp only [bind, EStateM.bind]
  cases h : ExceptT.run m s with
  | error e t => rw [h] at h1; exact h1
  | ok a t =>
    rw [h] at h1
    rcases a with (e | e) | a
    · exact h1
    · exact h1
    · exact h1

theorem int_range_loop_exc {β : Type} {P : State → Prop} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hbody : ∀ i hi b, ExcNonEl0 P (body i hi b))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ExcNonEl0 P (IntRange.forIn'.loop (m := SailM) range body value index aligned) := by
  fun_induction IntRange.forIn'.loop (m := SailM) range body value index aligned with
  | case1 value index aligned inside ih =>
    refine bind_exc (hbody index inside value) (fun step => ?_)
    cases step with
    | done v => exact pure_exc P v
    | yield v => exact ih v
  | case2 value index aligned outside =>
    exact pure_exc P value

theorem int_range_loop_excE {ρ β : Type} {P : State → Prop} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ρ (ForInStep β))
    (hbody : ∀ i hi b, ExcNonEl0E P (body i hi b))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ExcNonEl0E P (IntRange.forIn'.loop (m := SailME ρ) range body value index aligned) := by
  fun_induction IntRange.forIn'.loop (m := SailME ρ) range body value index aligned with
  | case1 value index aligned inside ih =>
    refine except_bind_exc (hbody index inside value) (fun step => ?_)
    cases step with
    | done v => exact pure_excE P v
    | yield v => exact ih v
  | case2 value index aligned outside =>
    exact pure_excE P value

end ExcNonEl0

omit hMF hSF in
/-- Projection onto `(FeatureImpl, TSTATE)`. -/
def tmeProj (s : State) := (s.regs.FeatureImpl, s.regs.TSTATE)

omit hMF hSF in
/-- Projection onto `(PSTATE.EL, FeatureImpl, TSTATE)`. -/
def elTmeProj (s : State) := (s.regs.PSTATE.EL, s.regs.FeatureImpl, s.regs.TSTATE)

omit hMF hSF in
/-- No open transaction (`¬FEAT_TME ∨ TSTATE.depth = 0`). -/
def TmeOk (s : State) : Prop :=
  featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0

omit hMF hSF in
/-- Post-EL-write invariant inside `AArch64_TakeException`: `PSTATE.EL ≠ 0#2` and `TmeOk`. -/
def PostEl (s : State) : Prop :=
  s.regs.PSTATE.EL ≠ 0#2 ∧ TmeOk s

omit hMF hSF in
theorem okInv_tmeOk_of_preserves {α : Type} {m : SailM α} (h : Preserves tmeProj m) :
    OkInv TmeOk m := by
  intro s v t hs hm
  have heq := h s v t hm
  have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg Prod.fst heq
  have h2 : t.regs.TSTATE = s.regs.TSTATE := congrArg Prod.snd heq
  rcases hs with hno | hz
  · exact .inl (by unfold featureAt at hno ⊢; rw [h1]; exact hno)
  · exact .inr (by rw [h2]; exact hz)

omit hMF hSF in
theorem okInv_postEl_of_preserves {α : Type} {m : SailM α} (h : Preserves elTmeProj m) :
    OkInv PostEl m := by
  intro s v t ⟨hel, htme⟩ hm
  have heq := h s v t hm
  have h0 : t.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg Prod.fst heq
  have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) heq
  have h2 : t.regs.TSTATE = s.regs.TSTATE := congrArg (fun p => p.2.2) heq
  refine ⟨by rw [h0]; exact hel, ?_⟩
  rcases htme with hno | hz
  · exact .inl (by unfold featureAt at hno ⊢; rw [h1]; exact hno)
  · exact .inr (by rw [h2]; exact hz)

omit hMF hSF in
/-- Projection onto the 5 registers used by `ErrCtx` / `MemErrCtx`:
`(FeatureImpl, TSTATE, _EDSCR, MDCCSR_EL0, PSTATE.nRW)`. -/
def errCoreProj (s : State) :=
  (s.regs.FeatureImpl, s.regs.TSTATE, s.regs.bank_BitVec_32 ._EDSCR,
    s.regs.bank_BitVec_64 .MDCCSR_EL0, s.regs.PSTATE.nRW)

/-- Precondition for `Mem_read` / `Mem_read__1` error-path EL non-EL0:
no active TME transaction, not halted, `EDSCR.HDE = 0`, and AArch64 (`PSTATE.nRW = 0`). -/
def ErrCtx (s : State) : Prop :=
  TmeOk s ∧
  IsaWitness.Std.Exception.haltedB s.regs = false ∧
  _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s.regs) = 0#1 ∧
  s.regs.PSTATE.nRW = 0#1

omit hMF hSF in
theorem errCtx_of_errCore {s t : State} (h : errCoreProj t = errCoreProj s) (hs : ErrCtx s) :
    ErrCtx t := by
  have hfeat : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.1) h
  have hts : t.regs.TSTATE = s.regs.TSTATE := congrArg (fun p => p.2.1) h
  have hed : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR :=
    congrArg (fun p => p.2.2.1) h
  have hmd : t.regs.bank_BitVec_64 .MDCCSR_EL0 = s.regs.bank_BitVec_64 .MDCCSR_EL0 :=
    congrArg (fun p => p.2.2.2.1) h
  have hnrw : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := congrArg (fun p => p.2.2.2.2) h
  have hedB : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
    unfold IsaWitness.Std.Exception.edscrB
    simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64, hed,
      hmd]
  have hhaltB : IsaWitness.Std.Exception.haltedB t.regs =
      IsaWitness.Std.Exception.haltedB s.regs := by
    unfold IsaWitness.Std.Exception.haltedB; rw [hedB]
  obtain ⟨htme, hhalt, hhde, hn⟩ := hs
  refine ⟨?_, by rw [hhaltB]; exact hhalt, by rw [hedB]; exact hhde, by rw [hnrw]; exact hn⟩
  rcases htme with hno | hz
  · exact .inl (by unfold featureAt at hno ⊢; rw [hfeat]; exact hno)
  · exact .inr (by rw [hts]; exact hz)

omit hMF hSF in
theorem okInv_errCtx_of_errCore {α : Type} {m : SailM α} (h : Preserves errCoreProj m) :
    OkInv ErrCtx m :=
  fun s v t hs hm => errCtx_of_errCore (h s v t hm) hs

omit hMF hSF in
theorem occLabel_errCore (k : Nat) : Preserves errCoreProj (occLabel k : SailM ChoiceLabel) :=
  fun _ _ _ h => by
    simp only [occLabel, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      EStateM.Result.ok.injEq] at h
    rcases h with ⟨_, rfl⟩; rfl

end IsaWitness.Std.Mem.MemReadOk
