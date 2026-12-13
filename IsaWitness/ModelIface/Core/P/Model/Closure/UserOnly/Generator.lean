/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Generator.Defs
import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Generator.Defs
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Primitives

public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly
set_option autoImplicit false

theorem mapUser {α β : Type} (f : α → β) (action : SailM α) (safe : UserOnly action) :
    UserOnly (f <$> action) := bindUser safe (fun value => pureUser (f value))

theorem castUser {γ β : Type} {a b : γ} (action : SailM β) (same : b = a) (safe : UserOnly action) :
    UserOnly (@Eq.ndrec_symm γ a (fun _ => SailM β) action b same) := by
  cases same
  exact safe

theorem bindUserE {ε α β : Type} (action : ExceptT ε SailM α) (next : α → ExceptT ε SailM β)
    (safe : UserOnly action.run) (rest : ∀ value, UserOnly (next value).run) :
    UserOnly ((action >>= next).run) := by
  show UserOnly (action.run >>= ExceptT.bindCont next)
  apply bindUser safe
  intro result
  cases result with
  | error e => exact pureUser (Except.error (α := β) e)
  | ok value => exact rest value

theorem pureUserE {ε α : Type} (value : α) : UserOnly ((pure value : ExceptT ε SailM α).run) :=
  pureUser (Except.ok (ε := ε) value)

theorem throwUserE {ε α : Type} (error : ε) : UserOnly ((throw error : ExceptT ε SailM α).run) :=
  pureUser (Except.error (α := α) error)

theorem liftUserE {ε α : Type} (action : SailM α) (safe : UserOnly action) :
    UserOnly ((ExceptT.lift action : ExceptT ε SailM α).run) :=
  mapUser Except.ok action safe

theorem monadLiftUserE {ε α : Type} (action : SailM α) (safe : UserOnly action) :
    UserOnly ((monadLift action : ExceptT ε SailM α).run) :=
  liftUserE action safe

theorem iteUserE {ε α : Type} {p : Prop} {inst : Decidable p} {yes no : ExceptT ε SailM α}
    (left : p → UserOnly yes.run) (right : ¬ p → UserOnly no.run) :
    UserOnly ((@ite _ p inst yes no).run) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using left h
  | isFalse h => simpa only [ite_eq_right h] using right h

theorem diteUserE {ε α : Type} {p : Prop} {inst : Decidable p} {yes : p → ExceptT ε SailM α}
    {no : ¬ p → ExceptT ε SailM α} (left : ∀ h, UserOnly (yes h).run)
    (right : ∀ h, UserOnly (no h).run) :
    UserOnly ((@dite _ p inst yes no).run) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using left h
  | isFalse h => simpa only [dite_eq_right h] using right h

theorem mapUserE {ε α β : Type} (f : α → β) (action : ExceptT ε SailM α)
    (safe : UserOnly action.run) : UserOnly ((f <$> action).run) := by
  show UserOnly (ExceptT.map f action).run
  simp only [ExceptT.map, ExceptT.run_mk]
  exact bindUser safe (fun result => by cases result <;> exact pureUser _)

theorem pureEarly {ε α : Type} (value : α) : SafeME (pure value : SailME ε α) := by
  unfold SafeME
  exact pureRuns (Except.ok (ε := Sail.Error exception ⊕ ε) value) (fun _ _ => trivial)

theorem throwEarly {ε α : Type} (value : ε) : SafeME (SailME.throw value : SailME ε α) := by
  unfold SafeME
  exact pureRuns (Except.error (α := α) (Sum.inr (α := Sail.Error exception) value)) (fun _ _ =>
      trivial)

theorem throwEarlyUser {ε α : Type} (reason : exception) :
    SafeME (throwThe (Sail.Error exception ⊕ ε) (Sum.inl (.User reason)) : SailME ε α) := by
  unfold SafeME
  exact pureRuns (Except.error (α := α) (.inl (.User reason) : Sail.Error exception ⊕ ε)) (fun _
      _ => trivial)

theorem bindEarly {ε α β : Type} {action : SailME ε α} {next : α → SailME ε β}
    (first : SafeME action) (rest : ∀ value, SafeME (next value)) :
    SafeME (action >>= next) := by
  unfold SafeME
  show Runs (fun _ => True) safeEarlyResult (fun _ _ => True)
    ((ExceptT.run action) >>= ExceptT.bindCont next)
  refine bindRuns first fun result => ?_
  cases result with
  | ok value => exact rest value
  | error reason =>
    apply pureRuns (Except.error (α := β) reason)
    intro state safe
    cases reason with
    | inl error => cases error <;> exact safe
    | inr value => exact safe

theorem iteEarly {ε α : Type} {p : Prop} {inst : Decidable p} {yes no : SailME ε α}
    (left : p → SafeME yes) (right : ¬ p → SafeME no) : SafeME (@ite _ p inst yes no) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using left h
  | isFalse h => simpa only [ite_eq_right h] using right h

theorem diteEarly {ε α : Type} {p : Prop} {inst : Decidable p} {yes : p → SailME ε α}
    {no : ¬ p → SailME ε α} (left : ∀ h, SafeME (yes h)) (right : ∀ h, SafeME (no h)) :
    SafeME (@dite _ p inst yes no) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using left h
  | isFalse h => simpa only [dite_eq_right h] using right h

theorem liftEarly {ε α : Type} (action : SailM α) (safe : UserOnly action) :
    SafeME (liftM action : SailME ε α) := by
  unfold SafeME
  show Runs (fun _ => True) safeEarlyResult (fun _ _ => True)
    (action >>= fun value => pure (Except.ok value))
  refine bindRuns ((userOnly_iff _).1 safe) fun value => ?_
  exact pureRuns (Except.ok value) (fun _ _ => trivial)

theorem runUserME {α : Type} (action : SailME α α) (safe : SafeME action) :
    UserOnly (PreSail.PreSailME.run action : SailM α) := by
  apply (userOnly_iff _).2
  unfold PreSail.PreSailME.run
  unfold SafeME at safe
  refine bindRuns safe fun result => ?_
  rcases result with (error | value) | value
  · cases error with
    | User reason => exact throwRuns reason (fun _ _ => trivial)
    | _ => exact (runs_iff).2 (fun _ invalid => False.elim invalid)
  · exact pureRuns value (fun _ _ => trivial)
  · exact pureRuns value (fun _ _ => trivial)

theorem runUserSME {α : Type} (action : SailME α α) (safe : SafeME action) :
    UserOnly (SailME.run action) :=
  runUserME action safe

theorem rowsUser {σ β : Type} (items : List σ) (start : β)
    (body : σ → β → SailM (ForInStep β)) (safe : ∀ a b, UserOnly (body a b)) :
    UserOnly (forIn items start body) := by
  induction items generalizing start with
  | nil => exact pureUser _
  | cons item rest ih =>
    simp only [List.forIn_cons]
    exact bindUser (safe item start) fun result => by
      cases result
      · exact pureUser _
      · exact ih _

theorem intLoopUser {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (safe : ∀ i member value, UserOnly (body i member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    UserOnly (IntRange.forIn'.loop range body value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    exact bindUser (safe index member value) fun result => by
      cases result
      · exact pureUser _
      · exact ih _
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact pureUser _

namespace Auto
end Auto

open Lean Elab Tactic

/-- Leaves with a source guard become proof goals. The closure never treats an unchecked primitive
  as safe. -/
macro "user_only_steps" : tactic => `(tactic| repeat' (first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine bindUser ?_ (fun _ => ?_))
  | (ev_head ite; refine iteEarly (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine diteEarly (fun _ => ?_) (fun _ => ?_))
  | (ev_head ite; refine iteUser (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine diteUser (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pureUser _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact readUser _)
  | (ev_head ArmFull.readReg; exact readUser _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact writeUser _ _)
  | (ev_head ArmFull.writeReg; exact writeUser _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact occLabelUser _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact logEventUser _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact chooseAtUser _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact writeByteUser _ _)
  | (ev_head EStateM.throw; exact throwUser _)
  | (ev_head ArmFull.sailThrow; exact throwUser _)
  | (ev_head ArmFull.assert; refine assertUser _ _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; refine assertUser _ _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; refine pickUser _ _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; refine rangeUser _ _ _ ?_)
  | (ev_head ArmFull.sqrt_real; refine sqrtUser _ ?_)
  | (ev_head ArmFull.sailTryCatch; refine catchUser ?_ (fun _ => ?_))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch; refine catchUser ?_ (fun _ => ?_))
  | (ev_head Functor.map; refine mapUser _ _ ?_)
  | (ev_head Eq.ndrec_symm; refine castUser _ _ ?_)
  | (ev_head List.forM; refine forMUser _ _ (fun _ => ?_))
  | (ev_head ForIn.forIn; refine rowsUser _ _ _ (fun _ _ => ?_))
  | (ev_head run Bind.bind; refine bindUserE _ _ ?_ (fun _ => ?_))
  | (ev_head run ite; refine iteEarly (fun _ => ?_) (fun _ => ?_))
  | (ev_head run dite; refine diteEarly (fun _ => ?_) (fun _ => ?_))
  | (ev_head run ite; refine iteUserE (fun _ => ?_) (fun _ => ?_))
  | (ev_head run dite; refine diteUserE (fun _ => ?_) (fun _ => ?_))
  | (ev_head run Pure.pure; exact pureUserE _)
  | (ev_head run MonadExcept.throw; exact throwUserE _)
  | (ev_head run MonadExceptOf.throw; exact throwUserE _)
  | (ev_head run ExceptT.lift; refine liftUserE _ ?_)
  | (ev_head run MonadLiftT.monadLift; refine monadLiftUserE _ ?_)
  | (ev_head run MonadLift.monadLift; refine monadLiftUserE _ ?_)
  | (ev_head run liftM; refine monadLiftUserE _ ?_)
  | (ev_head run Functor.map; refine mapUserE _ _ ?_)
  | (ev_head ArmFull.SailME.run; refine runUserSME _ ?_)
  | (ev_head Bind.bind; refine bindEarly ?_ (fun _ => ?_))
  | (ev_head Pure.pure; exact pureEarly _)
  | (ev_head ArmFull.SailME.throw; exact throwEarly _)
  | (ev_head MonadExcept.throw; exact throwEarlyUser _)
  | (ev_head MonadExceptOf.throw; exact throwEarlyUser _)
  | (ev_head run MonadExcept.throw; exact throwEarlyUser _)
  | (ev_head run MonadExceptOf.throw; exact throwEarlyUser _)
  | (ev_head throwThe; exact throwEarlyUser _)
  | (ev_head run throwThe; exact throwEarlyUser _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact throwEarly _)
  | (ev_head run ArmFull.SailME.throw; exact throwEarly _)
  | (ev_head run Bind.bind; refine bindEarly ?_ (fun _ => ?_))
  | (ev_head run Pure.pure; exact pureEarly _)
  | (ev_head run MonadLiftT.monadLift; refine liftEarly _ ?_)
  | (ev_head run MonadLift.monadLift; refine liftEarly _ ?_)
  | (ev_head run liftM; refine liftEarly _ ?_)
  | (ev_head MonadLiftT.monadLift; refine liftEarly _ ?_)
  | (ev_head MonadLift.monadLift; refine liftEarly _ ?_)
  | (ev_head liftM; refine liftEarly _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine runUserME _ ?_)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_known IsaWitness.Std.Kit.Closure.UserOnly.Auto
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])
  | assumption
  | rfl
  | decide))

elab "user_only" : tactic => do
  evalTactic (← `(tactic| user_only_steps))
  if let g :: _ ← getGoals then
    g.withContext do
      let target ← g.getType
      throwError "User-only closure needs explicit guard evidence or a checked action contract for \
          {target}"

elab "#user_only_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| user_only)
  propGenRun root (mkIdent `IsaWitness.Std.Kit.Closure.UserOnly.UserOnly)
    (mkIdent `IsaWitness.Std.Kit.Closure.UserOnly.Auto) script 0 none
end IsaWitness.Std.Kit.Closure.UserOnly
end
