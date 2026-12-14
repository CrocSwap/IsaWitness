/- SPDX-License-Identifier: Apache-2.0 -/
module
import Lean
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.SysOpsWCall
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-!
# S3 RCTX: `AArch64_RestrictPrediction` at EL0 (D1029)

At an EL0 strong state, `AArch64_RestrictPrediction val r` writes nothing: every path
either returns `.ok` or exits via `EndOfInstruction`, preserving `regs`, `mem`, and `tags`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Registers, memory, and tags unchanged (sufficient for `sI_same`). -/
def SameRMT (s t : State) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

theorem SameRMT.refl (s : State) : SameRMT s s := ⟨rfl, rfl, rfl⟩
theorem SameRMT.trans {a b c : State} (h1 : SameRMT a b) (h2 : SameRMT b c) : SameRMT a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem sameRMT_bump (n : Nat) (s : State) : SameRMT s (bumpState n s) := ⟨rfl, rfl, rfl⟩

theorem sameRMT_bumps (ks : List Nat) (s : State) : SameRMT s (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => exact SameRMT.refl s
  | cons k ks ih => exact (sameRMT_bump k s).trans (ih (bumpState k s))

theorem execInvW_rmt {W : Footprint} {sX s t : State} (h : SameRMT s t)
    (hs : ExecInvW W sX s) : ExecInvW W sX t :=
  sI_same s t h.1 h.2.1 h.2.2 hs

/-- Register query preserving `regs`, `mem`, `tags`. -/
def RQ (W : Footprint) (sX : State) {α : Type} (f : Regs → α) (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t, m s = .ok (f s.regs) t ∧ SameRMT s t

/-- Unconstrained-value query preserving `regs`, `mem`, `tags`. -/
def DQ (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧ SameRMT s t

/-- Runs to `.ok` or `EndOfInstruction`, preserving `regs`, `mem`, `tags`. -/
def EQ (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t,
    ((∃ v, m s = .ok v t) ∨ m s = .error (.User (.Error_ExceptionTaken ())) t) ∧ SameRMT s t

variable {W : Footprint} {sX : State}

theorem rq_pure {α : Type} (x : α) : RQ W sX (fun _ => x) (pure x : SailM α) :=
  fun s _ => ⟨s, rfl, SameRMT.refl s⟩

theorem rq_readReg {α : Type} (R : RegisterRef Regs α) :
    RQ W sX (fun r => R.get r) (readReg R : SailM α) :=
  fun s _ => ⟨s, PreSail.readReg_apply R s, SameRMT.refl s⟩

theorem rq_el2 : RQ W sX (fun r => SimdAccess.el2At r) (EL2Enabled ()) := fun s hs => by
  have hU := hs.1.1.1.1.user
  exact ⟨_, SimdAccess.el2Query_run s hU.noAArch32Above hU.aa64el0, sameRMT_bumps _ _⟩

theorem rq_feat (f : Feature) : RQ W sX (fun r => featureAt r f) (IsFeatureImplemented f) :=
  fun s _ => ⟨s, feature_run' f s, SameRMT.refl s⟩

theorem rq_haveEL (el : BitVec 2) : RQ W sX (fun r => Regime.haveEL r el) (HaveEL el) :=
  fun s _ => ⟨s, Regime.haveEL_run el s, SameRMT.refl s⟩

theorem rq_halted : RQ W sX (fun r => haltedAt r) (Halted ()) :=
  fun s _ => ⟨s, IsaWitness.Std.halted_run s, SameRMT.refl s⟩

theorem rq_edscr : RQ W sX (fun r => IsaWitness.Std.Exception.edscrB r) (EDSCR_read ()) :=
  fun s _ => ⟨s, edscr_read_run' s, SameRMT.refl s⟩

theorem rq_isInHost : RQ W sX (fun r => SimdAccess.hostAt r) (IsInHost ()) := fun s hs => by
  have hU := hs.1.1.1.1.user
  exact ⟨_, SimdAccess.isInHost_run s hU.el0 hU.noAArch32Above hU.aa64el0, sameRMT_bumps _ _⟩

theorem rq_bind {α β : Type} {f : Regs → α} {g : α → Regs → β}
    {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, RQ W sX (g v) (k v)) :
    RQ W sX (fun r => g (f r) r) (m >>= k) := fun s hs => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  obtain ⟨t2, hrun2, hf2⟩ := hk (f s.regs) t (execInvW_rmt hf hs)
  refine ⟨t2, ?_, hf.trans hf2⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hf.1]

theorem rq_ite {α : Type} (c : Bool) {f1 f2 : Regs → α} {a b : SailM α}
    (h1 : RQ W sX f1 a) (h2 : RQ W sX f2 b) :
    RQ W sX (fun r => if c then f1 r else f2 r) (if c then a else b) := by
  cases c
  · exact h2
  · exact h1

theorem rq_map {α β : Type} {f : Regs → α} {m : SailM α} (g : α → β) (hm : RQ W sX f m) :
    RQ W sX (fun r => g (f r)) (g <$> m) := fun s hs => by
  obtain ⟨t, hrun, hf⟩ := hm s hs
  refine ⟨t, ?_, hf⟩
  change EStateM.map g m s = _
  unfold EStateM.map; rw [hrun]

theorem rq_bindD {α β : Type} {f : Regs → β} {m : SailM α} {k : α → SailM β}
    (hm : ∀ s, ∃ v t, m s = .ok v t ∧ SameRMT s t) (hk : ∀ v, RQ W sX f (k v)) :
    RQ W sX f (m >>= k) := fun s hs => by
  obtain ⟨v, t, hrun, hf⟩ := hm s
  obtain ⟨t2, hrun2, hf2⟩ := hk v t (execInvW_rmt hf hs)
  exact ⟨t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hf.1], hf.trans hf2⟩

theorem drawBool_ok (n : Nat) : ∀ s, ∃ v t,
    (do let l ← PreSail.occLabel n; undefined_bool_at l () : SailM Bool) s = .ok v t ∧
    SameRMT s t :=
  fun s => ⟨_, _, rfl, sameRMT_bump n s⟩

theorem drawBv_ok (n k : Nat) : ∀ s, ∃ v t,
    (do let l ← PreSail.occLabel n; undefined_bitvector_at l k : SailM (BitVec k)) s = .ok v t ∧
    SameRMT s t :=
  fun s => ⟨_, _, rfl, sameRMT_bump n s⟩

theorem occ_ok (n : Nat) : ∀ s, ∃ v t, (PreSail.occLabel n : SailM ChoiceLabel) s = .ok v t ∧
    SameRMT s t :=
  fun s => ⟨_, _, rfl, sameRMT_bump n s⟩

theorem undefB_ok (l : ChoiceLabel) : ∀ s, ∃ v t, (undefined_bool_at l () : SailM Bool) s =
    .ok v t ∧ SameRMT s t :=
  fun s => ⟨_, _, rfl, SameRMT.refl s⟩

theorem undefBv_ok (l : ChoiceLabel) (k : Nat) : ∀ s, ∃ v t,
    (undefined_bitvector_at l k : SailM (BitVec k)) s = .ok v t ∧ SameRMT s t :=
  fun s => ⟨_, _, rfl, SameRMT.refl s⟩

theorem dq_of_rq {α : Type} {f : Regs → α} {m : SailM α} (h : RQ W sX f m) : DQ W sX m :=
  fun s hs => let ⟨t, hr, hf⟩ := h s hs; ⟨f s.regs, t, hr, hf⟩

theorem dq_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : DQ W sX m) (hk : ∀ v, DQ W sX (k v)) : DQ W sX (m >>= k) := fun s hs => by
  obtain ⟨v, t, hrun, hf⟩ := hm s hs
  obtain ⟨v2, t2, hrun2, hf2⟩ := hk v t (execInvW_rmt hf hs)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2], hf.trans hf2⟩

theorem dq_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : DQ W sX a) (h2 : DQ W sX b) : DQ W sX (if c then a else b) := by
  by_cases hc : c
  · simp [hc]; exact h1
  · simp [hc]; exact h2

theorem dq_ite' {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : c → DQ W sX a) (h2 : ¬c → DQ W sX b) : DQ W sX (if c then a else b) := by
  by_cases hc : c
  · simp [hc]; exact h1 hc
  · simp [hc]; exact h2 hc

theorem dq_map {α β : Type} {m : SailM α} (g : α → β) (hm : DQ W sX m) : DQ W sX (g <$> m) :=
  fun s hs => by
    obtain ⟨v, t, hrun, hf⟩ := hm s hs
    refine ⟨g v, t, ?_, hf⟩
    change EStateM.map g m s = _
    unfold EStateM.map; rw [hrun]

theorem dq_occ (n : Nat) : DQ W sX (PreSail.occLabel n) := fun s _ => occ_ok n s
theorem dq_undefBool (l : ChoiceLabel) : DQ W sX (undefined_bool_at l ()) :=
  fun s _ => undefB_ok l s
theorem dq_undefBv (l : ChoiceLabel) (k : Nat) : DQ W sX (undefined_bitvector_at l k) :=
  fun s _ => undefBv_ok l k s

theorem dq_secureOnly : DQ W sX (SecureOnlyImplementation ()) := fun s _ => by
  have h : SecureOnlyImplementation () = (pure true : SailM Bool) := by
    simp only [SecureOnlyImplementation, __IMPDEF_boolean, ImpDefBool, String.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
  rw [h]; exact ⟨true, s, rfl, SameRMT.refl s⟩

theorem eq_of_dq {α : Type} {m : SailM α} (h : DQ W sX m) : EQ W sX m := fun s hs => by
  obtain ⟨v, t, hr, hf⟩ := h s hs
  exact ⟨t, Or.inl ⟨v, hr⟩, hf⟩

theorem eq_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EQ W sX m) (hk : ∀ v, EQ W sX (k v)) : EQ W sX (m >>= k) := fun s hs => by
  obtain ⟨t, hr, hf⟩ := hm s hs
  rcases hr with ⟨v, hv⟩ | he
  · obtain ⟨t2, hr2, hf2⟩ := hk v t (execInvW_rmt hf hs)
    exact ⟨t2, by rw [IsaWitness.Std.Regime.bind_okS hv]; exact hr2, hf.trans hf2⟩
  · refine ⟨t, Or.inr ?_, hf⟩
    change EStateM.bind m k s = _
    simp only [EStateM.bind, he]

theorem eq_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : EQ W sX a) (h2 : EQ W sX b) : EQ W sX (if c then a else b) := by
  by_cases hc : c
  · simp [hc]; exact h1
  · simp [hc]; exact h2

theorem eq_endOfInstr : EQ W sX (EndOfInstruction ()) :=
  fun s _ => ⟨s, Or.inr rfl, SameRMT.refl s⟩

private theorem dq_pick {α : Type} (l : ChoiceLabel) (a : α) (xs : List α) :
    DQ W sX (internal_pick_at l (a :: xs) : SailM α) :=
  fun s _ => ⟨_, s, rfl, SameRMT.refl s⟩

private theorem dq_apply {α : Type} {m : SailM α} {s t : State} (hm : DQ W sX m)
    (ht : ExecInvW W sX t) (hf : SameRMT s t) : ∃ v t2, m t = .ok v t2 ∧ SameRMT s t2 := by
  obtain ⟨v, t2, hr, hf2⟩ := hm t ht
  exact ⟨v, t2, hr, hf.trans hf2⟩

private theorem rq_elUsing (el : BitVec 2) (hne : el ≠ EL0) :
    RQ W sX (fun _ => false) (ELUsingAArch32 el) := fun s hs => by
  have hU := hs.1.1.1.1.user
  have hfr := IsaWitness.Std.Translate.Proof.elUsing_frame el s
  refine ⟨_, ?_, hfr.1, hfr.2.1, hfr.2.2.2.2.2.2⟩
  rw [Regime.elUsing_run el s hne, Regime.elUsing_false el s hU.noAArch32Above hne]

private theorem dq_bind_elUsing {β : Type} (el : BitVec 2) (hne : el ≠ EL0) {k : Bool → SailM β}
    (hk : DQ W sX (k false)) : DQ W sX (ELUsingAArch32 el >>= k) := fun s hs => by
  obtain ⟨t, hr, hf⟩ := rq_elUsing (W := W) (sX := sX) el hne s hs
  obtain ⟨v2, t2, hr2, hf2⟩ := hk t (execInvW_rmt hf hs)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hr, hr2], hf.trans hf2⟩

private theorem dq_haveRME : DQ W sX (HaveRME ()) := dq_of_rq (rq_feat _)

private theorem sameRMT_skip (ks : List Nat) (s : State) : SameRMT s (skipState ks s) := by
  induction ks generalizing s with
  | nil => exact SameRMT.refl s
  | cons k ks ih => exact (sameRMT_bump k s).trans (ih (bumpState k s))

private theorem dq_targetSec (ns nse : BitVec 1) : DQ W sX (TargetSecurityState ns nse) :=
  fun s hs => by
  have hU := hs.1.1.1.1.user
  have hel : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_strong hs
  have hr := IsaWitness.Std.Mem.securityStateAtEL_run' EL0 rfl s hU.noAArch32Above
    hU.securityEncoding
  have hf : SameRMT s (skipState (IsaWitness.Std.Mem.security0Sites s.regs) s) :=
    sameRMT_skip _ s
  unfold TargetSecurityState
  rw [IsaWitness.Std.Regime.bind_okS (PreSail.readReg_apply _ s), hel,
    IsaWitness.Std.Regime.bind_okS hr]
  refine dq_apply ?_ (execInvW_rmt hf hs) hf
  repeat' (first
    | exact dq_occ _ | exact dq_haveRME | exact dq_pick _ _ _ | exact dq_of_rq (rq_pure _)
    | (unfold undefined_SecurityState) | apply dq_bind | apply dq_ite | split | intro _)

attribute [local irreducible] RQ DQ EQ

meta def rcHead (e : Lean.Expr) : String :=
  match e.consumeMData.getAppFn.constName? with
  | some (.str _ last) => last
  | _ => ""

meta def rcIsDraw (x : Lean.Expr) : Bool :=
  let x := x.consumeMData
  rcHead x == "bind" && x.getAppNumArgs == 6 && rcHead x.getAppArgs[4]! == "occLabel"

meta def rcNorm (g : Lean.MVarId) (ty : Lean.Expr) : Lean.MetaM (Option Lean.MVarId) := do
  let m := ty.getAppArgs.back!.consumeMData
  let mut m' := m
  if m.isLet || m.isHeadBetaTarget then
    m' ← Lean.Meta.whnfCore m
  else if let some c := m.getAppFn.constName? then
    if ← Lean.Meta.isMatcher c then
      if let .reduced e ← Lean.Meta.reduceMatcher? m then m' := e
  if m' == m then return none
  return some (← g.replaceTargetDefEq
    (Lean.mkAppN ty.getAppFn (ty.getAppArgs.set! (ty.getAppNumArgs - 1) m')))

meta def rcGo (g : Lean.MVarId) (t : Lean.TSyntax `tactic) :
    Lean.Elab.Tactic.TacticM (List Lean.MVarId) :=
  Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic t)

meta def rcUnfold (g : Lean.MVarId) (m : Lean.Expr) (what : String) :
    Lean.Elab.Tactic.TacticM (List Lean.MVarId) := do
  let some c := m.getAppFn.constName? | throwError "rc: {what} head {m.getAppFn}"
  if ← Lean.Meta.isMatcher c then return ← rcGo g (← `(tactic| split))
  unless c.getPrefix == `ArmFull.Functions || c.getPrefix == `ArmFull do
    throwError "rc: {what} head {c}"
  rcGo g (← `(tactic| (unfold $(Lean.mkIdent c):ident; try dsimp only)))

meta def rcRqStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) :=
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if let some g' ← rcNorm g ty then return [g']
  unless rcHead ty == "RQ" do throwError "rcRq: not RQ"
  let m := ty.getAppArgs.back!.consumeMData
  match rcHead m with
  | "pure" => rcGo g (← `(tactic| exact rq_pure _))
  | "bind" =>
    let x := m.getAppArgs[4]!.consumeMData
    if rcIsDraw x then
      rcGo g (← `(tactic| first | apply rq_bindD (drawBool_ok _) | apply rq_bindD (drawBv_ok _ _)))
    else match rcHead x with
      | "occLabel" => rcGo g (← `(tactic| apply rq_bindD (occ_ok _)))
      | "undefined_bool_at" => rcGo g (← `(tactic| apply rq_bindD (undefB_ok _)))
      | "undefined_bitvector_at" => rcGo g (← `(tactic| apply rq_bindD (undefBv_ok _ _)))
      | _ => rcGo g (← `(tactic| apply rq_bind))
  | "ite" => rcGo g (← `(tactic| apply rq_ite))
  | "map" => rcGo g (← `(tactic| apply rq_map))
  | "assert" => rcGo g (← `(tactic| exact fun s _ => ⟨s, rfl, SameRMT.refl s⟩))
  | "readReg" => rcGo g (← `(tactic| exact rq_readReg _))
  | "EL2Enabled" => rcGo g (← `(tactic| exact rq_el2))
  | "IsFeatureImplemented" => rcGo g (← `(tactic| exact rq_feat _))
  | "HaveEL" => rcGo g (← `(tactic| exact rq_haveEL _))
  | "Halted" => rcGo g (← `(tactic| exact rq_halted))
  | "EDSCR_read" => rcGo g (← `(tactic| exact rq_edscr))
  | "IsInHost" => rcGo g (← `(tactic| exact rq_isInHost))
  | _ => rcUnfold g m "RQ"

meta def rcDqStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) :=
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if let some g' ← rcNorm g ty then return [g']
  if rcHead ty == "RQ" then return ← rcRqStep g
  unless rcHead ty == "DQ" do throwError "rcDq: not DQ"
  let m := ty.getAppArgs.back!.consumeMData
  match rcHead m with
  | "bind" => rcGo g (← `(tactic| apply dq_bind))
  | "ite" => rcGo g (← `(tactic| apply dq_ite))
  | "map" => rcGo g (← `(tactic| apply dq_map))
  | "occLabel" => rcGo g (← `(tactic| exact dq_occ _))
  | "undefined_bool_at" => rcGo g (← `(tactic| exact dq_undefBool _))
  | "undefined_bitvector_at" => rcGo g (← `(tactic| exact dq_undefBv _ _))
  | "SecureOnlyImplementation" => rcGo g (← `(tactic| exact dq_secureOnly))
  | "pure" | "assert" | "readReg" | "EL2Enabled" | "IsFeatureImplemented" | "HaveEL" | "Halted" |
    "EDSCR_read" | "IsInHost" => rcGo g (← `(tactic| apply dq_of_rq))
  | _ => rcUnfold g m "DQ"

meta def rcAll (step : Lean.MVarId → Lean.Elab.Tactic.TacticM (List Lean.MVarId)) :
    Lean.Elab.Tactic.TacticM Unit := do
  let mut todo := (← Lean.Elab.Tactic.getGoals)
  let mut fuel := 20000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      todo := (← step g) ++ rest
  unless todo.isEmpty do throwError "rc: out of fuel"
  Lean.Elab.Tactic.setGoals []

elab "rc_rq_all" : tactic => rcAll rcRqStep

meta def rcStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if rcHead ty == "EQ" then
    let m := ty.getAppArgs.back!.consumeMData
    if !(m.find? fun e => e.isConstOf ``EndOfInstruction).isSome then
      return ← rcGo g (← `(tactic| apply eq_of_dq))
    match rcHead m with
    | "bind" => return ← rcGo g (← `(tactic| apply eq_bind))
    | "ite" => return ← rcGo g (← `(tactic| apply eq_ite))
    | "EndOfInstruction" => return ← rcGo g (← `(tactic| exact eq_endOfInstr))
    | _ => return ← rcGo g (← `(tactic| apply eq_of_dq))
  if rcHead ty == "DQ" then
    let m := ty.getAppArgs.back!.consumeMData
    match rcHead m with
    | "internal_pick_at" => return ← rcGo g (← `(tactic| exact dq_pick _ _ _))
    | "HaveRME" => return ← rcGo g (← `(tactic| exact dq_haveRME))
    | "TargetSecurityState" => return ← rcGo g (← `(tactic| exact dq_targetSec _ _))
    | "ELUsingAArch32" => return ← rcGo g (← `(tactic| exact dq_of_rq (rq_elUsing _ (by decide))))
    | "bind" =>
      if rcHead m.getAppArgs[4]! == "ELUsingAArch32" then
        return ← rcGo g (← `(tactic| apply dq_bind_elUsing _ (by decide)))
    | "ite" =>
      return ← rcGo g (← `(tactic| first
        | refine dq_ite' (fun h => absurd h (by decide)) fun _ => ?_
        | apply dq_ite))
    | _ => pure ()
  rcDqStep g

elab "dq_rp" : tactic => rcAll rcStep

private theorem dq_execCntxt (l : ChoiceLabel) : DQ W sX (undefined_ExecutionCntxt l ()) := by
  unfold undefined_ExecutionCntxt; dq_rp

private theorem dq_elIsInHost (el : BitVec 2) : DQ W sX (ELIsInHost el) := by
  unfold ELIsInHost
  apply dq_bind
  · dq_rp
  intro w2
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun _ => ?_
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun h3 => ?_
  refine dq_ite' (fun _ => by dq_rp) fun h2 => ?_
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun h1 => ?_
  refine dq_ite' (fun _ => by dq_rp) fun h0 => ?_
  exfalso
  rcases Regime.bit2_cases el with rfl | rfl | rfl | rfl <;> revert h3 h2 h1 h0 <;> decide

private theorem dq_vmid : DQ W sX (VMID_read ()) := by unfold VMID_read; dq_rp
private theorem dq_asid : DQ W sX (ASID_read ()) := by
  unfold ASID_read
  apply dq_bind
  · dq_rp
  intro w5
  apply dq_ite
  · dq_rp
  apply dq_bind_elUsing EL1 (by decide)
  refine dq_ite' (fun _ => by dq_rp) fun h => (h rfl).elim

meta def rcStep2 (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if rcHead ty == "DQ" then
    let m := ty.getAppArgs.back!.consumeMData
    match rcHead m with
    | "undefined_ExecutionCntxt" => return ← rcGo g (← `(tactic| exact dq_execCntxt _))
    | "ELIsInHost" => return ← rcGo g (← `(tactic| exact dq_elIsInHost _))
    | "VMID_read" => return ← rcGo g (← `(tactic| exact dq_vmid))
    | "ASID_read" => return ← rcGo g (← `(tactic| exact dq_asid))
    | _ => pure ()
  rcStep g

elab "rc_eq" : tactic => rcAll rcStep2

theorem eq_restrictPrediction (val : BitVec 64) (r : RestrictType) :
    EQ W sX (AArch64_RestrictPrediction val r) := by
  unfold AArch64_RestrictPrediction
  simp only []
  rc_eq

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
