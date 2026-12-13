/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! # `Branchtypetaken ≠ RESET` is kept by the model's programs

`BttKeep p`: every run of `p` (ok or error) from a state whose `Branchtypetaken` is not `RESET` ends
    in such a state.
It is closed under the ArmFull constructs (`bttClosed`)
a register write keeps it unless it writes `RESET` to
`Branchtypetaken` (`writeRegOther`, `writeRegBtt`). The functions that take the branch type as a
    parameter
(`Hint_Branch`, `BranchTo`, `BranchToAddr`, `BXWritePC`, `BranchWritePC` and the two
 unconditional-branch executes)
keep it when the argument is not `RESET` (`BP`)
every call site passes a literal (or a choice of literals) other
than `RESET`, which the generator's `btt_param` rule checks. Generation (`#btt_gen`) fails at a
    function that could
write `RESET` (the reset entries).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false

open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Btt
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (fin)

/-- Every run (ok or error) from a state whose `Branchtypetaken` is not `RESET` ends in such a
    state. -/
@[irreducible] def BttKeep {α : Type} (p : M α) : Prop :=
  ∀ s : St, s.regs.Branchtypetaken ≠ BranchType.BranchType_RESET → (fin (p s)).regs.Branchtypetaken
      ≠ BranchType.BranchType_RESET

theorem bttKeep_iff {α : Type} (p : M α) : BttKeep p ↔
    ∀ s : St, s.regs.Branchtypetaken ≠ BranchType.BranchType_RESET →
        (fin (p s)).regs.Branchtypetaken ≠ BranchType.BranchType_RESET :=
      by
  unfold BttKeep; exact Iff.rfl

theorem of_frame {α : Type} (p : M α)
    (h : ∀ s : St, (fin (p s)).regs.Branchtypetaken = s.regs.Branchtypetaken) :
    BttKeep p := (bttKeep_iff p).2 fun s hs => (h s).symm ▸ hs

theorem pureK {α : Type} (a : α) : BttKeep (pure a : M α) := of_frame _ (fun _ => rfl)
theorem throwK {α : Type} (e : Sail.Error ArmFull.exception) : BttKeep (EStateM.throw e : M α) :=
  of_frame _ (fun _ => rfl)

theorem bindK {α β : Type} (p : M α) (f : α → M β) (hp : BttKeep p) (hf : ∀ a, BttKeep (f a)) :
    BttKeep (p >>= f) := by
  rw [bttKeep_iff] at hp ⊢
  intro s hs
  have h0 := hp s hs
  simp only [Bind.bind, EStateM.bind]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact (bttKeep_iff _).1 (hf a) s₁ h0
  | error e s₁ => intro h0; exact h0

theorem tryCatchK {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : BttKeep p)
    (hh : ∀ e, BttKeep (h e)) : BttKeep (EStateM.tryCatch p h : M α) := by
  rw [bttKeep_iff] at hp ⊢
  intro s hs
  have h0 := hp s hs
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ => intro h0; exact (bttKeep_iff _).1 (hh e) s₁ h0

theorem readRegK {α : Type} (r : RegisterRef ArmFull.Regs α) : BttKeep (readReg r : M α) :=
  of_frame _ (fun _ => rfl)
theorem logEventK (e : Sail.ConcurrencyInterfaceV1.Event) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := of_frame _ (fun _ => rfl)
theorem occLabelK (n : Nat) : BttKeep (occLabel n : M ChoiceLabel) := of_frame _ (fun _ => rfl)
theorem chooseAtK (q : Sail.Primitive) (l : ChoiceLabel) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) :=
      of_frame _ (fun _ => rfl)
theorem writeByteK (a : Nat) (v : BitVec 8) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) :=
      of_frame _ (fun _ => rfl)
theorem readBytesK (n a : Nat) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool))
        :=
      by
  refine of_frame _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
      ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl
theorem memReadK {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindK _ _ (logEventK _) (fun _ => bindK _ _ (readBytesK _ _) (fun r => ?_))
  first | exact pureK _ | (split <;> first | exact pureK _ | exact throwK _)

/-- A write to a register other than `Branchtypetaken`. -/
theorem writeRegOther {α : Type} (r : RegisterRef Regs α) (v : α)
    (h : ∀ regs : Regs, (r.set v regs).Branchtypetaken = regs.Branchtypetaken) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v : M PUnit) :=
  of_frame _ (fun s => h s.regs)

/-- A write of a non-`RESET` branch type. -/
theorem writeRegBtt (v : BranchType) (hv : v ≠ BranchType.BranchType_RESET) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg Register.Branchtypetaken v : M PUnit) :=
  (bttKeep_iff _).2 fun _ _ => hv

theorem bttClosed : CS.ClosedCS @BttKeep where
  pure := pureK
  bind := bindK
  throw := throwK
  readReg := readRegK
  logEvent := logEventK
  occLabel := occLabelK
  chooseAt := chooseAtK
  memRead := memReadK
  writeByte := writeByteK
  tryCatch := tryCatchK


/-- A branch type that is not `RESET`: a literal, a parameter with that fact, or a choice between
    literals. -/
macro "btt_ne" : tactic => `(tactic| first
    | assumption
    | decide
    | (split <;> decide)
    | (simp_all)
    | (intro h; cases h))

/-- The register-write rule. -/
macro "btt_write" : tactic => `(tactic| first
  | (refine IsaWitness.Std.UserView.Btt.writeRegBtt _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.writeRegOther _ _ ?_; intro _; reg_read_eq))

/-- Functions taking a branch type parameter: kept when the argument is not `RESET` (each rule
    guarded by its head). -/
macro "btt_param" : tactic => `(tactic| first
  | (ev_head ArmFull.Functions.Hint_Branch; refine IsaWitness.Std.UserView.Btt.BP.hint_Branch _ ?_;
     btt_ne)
  | (ev_head ArmFull.Functions.BranchTo; refine IsaWitness.Std.UserView.Btt.BP.branchTo _ _ _ ?_;
     btt_ne)
  | (ev_head ArmFull.Functions.BranchToAddr;
     refine IsaWitness.Std.UserView.Btt.BP.branchToAddr _ _ ?_; btt_ne)
  | (ev_head ArmFull.Functions.BXWritePC; refine IsaWitness.Std.UserView.Btt.BP.bxWritePC _ _ ?_;
     btt_ne)
  | (ev_head ArmFull.Functions.BranchWritePC;
     refine IsaWitness.Std.UserView.Btt.BP.branchWritePC _ _ ?_; btt_ne)
  | (ev_head ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate;
     refine IsaWitness.Std.UserView.Btt.BP.branchImm _ _ ?_; btt_ne)
  | (ev_head ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register;
     refine IsaWitness.Std.UserView.Btt.BP.branchReg _ _ _ _ _ _ ?_; btt_ne))

macro "btt_old_step" : tactic => `(tactic| first
  | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
  | ev_known IsaWitness.Std.UserView.Btt.BttAuto
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
  | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
  | btt_param
  | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

open Lean Elab Tactic Meta in
/-- Read the goal's program once and choose the one rule its head selects (old full step as
    fallback). -/
meta def bttPick (t : Expr) : TacticM (TSyntax `tactic) := do
  let some p0 := t.getAppArgs.back? | `(tactic| btt_old_step)
  let isRun := p0.getAppFn.constName? == some ``ExceptT.run
  let p := if isRun then p0.getAppArgs.back!.consumeMData else p0
  let f := p.getAppFn
  if f.isLambda then return ← `(tactic| first | ev_beta | btt_old_step)
  if p.isLet then return ← `(tactic| first | ev_jp | btt_old_step)
  let some n := f.constName? | `(tactic| btt_old_step)
  if isRun then
    match n with
    | ``Bind.bind => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.bindE IsaWitness.Std.UserView.Btt.bttClosed _ _ ?_
              (fun _ => ?_)
        | btt_old_step)
    | ``ite => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.iteE IsaWitness.Std.UserView.Btt.bttClosed _ _ _ ?_
              ?_
        | btt_old_step)
    | ``dite => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.diteE IsaWitness.Std.UserView.Btt.bttClosed _ _ _
              (fun _ => ?_) (fun _ => ?_)
        | btt_old_step)
    | ``Pure.pure => `(tactic| first
        | exact IsaWitness.Std.Kit.Closure.CS.pureE IsaWitness.Std.UserView.Btt.bttClosed _
        | btt_old_step)
    | ``MonadExcept.throw
    | ``MonadExceptOf.throw => `(tactic| first
        | exact IsaWitness.Std.Kit.Closure.CS.throwE IsaWitness.Std.UserView.Btt.bttClosed _
        | btt_old_step)
    | ``ExceptT.lift => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.liftE IsaWitness.Std.UserView.Btt.bttClosed _ ?_
        | btt_old_step)
    | ``MonadLiftT.monadLift
    | ``MonadLift.monadLift
    | ``liftM => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.monadLiftE IsaWitness.Std.UserView.Btt.bttClosed _ ?_
        | btt_old_step)
    | ``ArmFull.SailME.throw => `(tactic| first
        | exact IsaWitness.Std.Kit.Closure.CS.throwSME IsaWitness.Std.UserView.Btt.bttClosed _
        | btt_old_step)
    | ``Functor.map => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.mapE IsaWitness.Std.UserView.Btt.bttClosed _ _ ?_
        | btt_old_step)
    | _ => `(tactic| btt_old_step)
  else
    if (← getEnv).contains (`IsaWitness.Std.UserView.Btt.BttAuto ++ n) &&
        !(bttParamHeads.contains n) then
      return ← `(tactic| first | ev_known IsaWitness.Std.UserView.Btt.BttAuto | btt_old_step)
    if bttParamHeads.contains n then return ← `(tactic| first | btt_param | btt_old_step)
    match n with
    | ``Bind.bind => `(tactic| first
        | refine (IsaWitness.Std.UserView.Btt.bttClosed).bind _ _ ?_ (fun _ => ?_)
        | btt_old_step)
    | ``ite => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.iteG IsaWitness.Std.UserView.Btt.bttClosed _ _ _ ?_
              ?_
        | btt_old_step)
    | ``dite => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.diteG IsaWitness.Std.UserView.Btt.bttClosed _ _ _
              (fun _ => ?_) (fun _ => ?_)
        | btt_old_step)
    | ``Functor.map => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.mapG IsaWitness.Std.UserView.Btt.bttClosed _ _ ?_
        | btt_old_step)
    | ``Pure.pure => `(tactic| first
        | cs_pure IsaWitness.Std.UserView.Btt.bttClosed
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).pure _
        | btt_old_step)
    | ``Sail.ConcurrencyInterfaceV1.PreSail.readReg => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).readReg _
        | btt_old_step)
    | ``EStateM.throw => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).throw _
        | btt_old_step)
    | ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg => `(tactic| first | btt_write | btt_old_step)
    | ``ArmFull.writeReg => `(tactic| first | (unfold ArmFull.writeReg; btt_write) | btt_old_step)
    | ``ArmFull.SailME.run => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.runSME IsaWitness.Std.UserView.Btt.bttClosed _ ?_
        | btt_old_step)
    | ``ArmFull.readReg => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).readReg _
        | btt_old_step)
    | ``ArmFull.sailThrow => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).throw _
        | btt_old_step)
    | ``ArmFull.occLabel => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).occLabel _
        | btt_old_step)
    | ``ArmFull.assert => `(tactic| first
        | exact IsaWitness.Std.Kit.Closure.CS.assertG IsaWitness.Std.UserView.Btt.bttClosed _ _
        | btt_old_step)
    | ``Eq.ndrec_symm => `(tactic| first
        | refine IsaWitness.Std.Kit.Closure.CS.ndrecG IsaWitness.Std.UserView.Btt.bttClosed _ _ ?_
        | btt_old_step)
    | ``Sail.ConcurrencyInterfaceV1.PreSail.logEvent => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).logEvent _
        | btt_old_step)
    | ``Sail.ConcurrencyInterfaceV1.PreSail.occLabel => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).occLabel _
        | btt_old_step)
    | ``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt => `(tactic| first
        | exact (IsaWitness.Std.UserView.Btt.bttClosed).chooseAt _ _
        | btt_old_step)
    | _ =>
      let env ← getEnv
      if Lean.Meta.isMatcherCore env n then `(tactic| first | ev_cases | btt_old_step)
      else if isCasesOnRecursor env n || (env.find? n matches some (.recInfo _)) then
          `(tactic| first
          | ev_casesOn
          | btt_old_step)
      else if (`ArmFull.Functions).isPrefixOf n then `(tactic| first
          | ev_unfold_head
          | btt_old_step)
      else if (`ArmFull).isPrefixOf n &&
          (n.toString.startsWith "ArmFull.undefined_" || n == ``ArmFull.internal_pick_at) then
        `(tactic| first | cs_prims IsaWitness.Std.UserView.Btt.bttClosed | btt_old_step)
      else `(tactic| btt_old_step)
where bttParamHeads : List Name := [``ArmFull.Functions.Hint_Branch, ``ArmFull.Functions.BranchTo,
    ``ArmFull.Functions.BranchToAddr, ``ArmFull.Functions.BXWritePC,
        ``ArmFull.Functions.BranchWritePC,
    ``ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate,
    ``ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register]


open Lean Elab Tactic Meta in
/-- Direct proof terms for the three hottest combinator heads (no syntax elaboration): `bind`,
    `ite`, `dite`.
`none` when the head is another one or the closing check fails
    (the caller then runs the syntax rule). -/
meta def bttDirect (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let args := t.getAppArgs
  unless args.size == 2 do return none
  let p := args[1]!
  let C := mkConst ``IsaWitness.Std.UserView.Btt.bttClosed
  let cTy ← whnf (← inferType C)
  unless cTy.isAppOfArity ``IsaWitness.Std.Kit.Closure.CS.ClosedCS 1 do return none
  let P := cTy.appArg!
  let goalOf (ty e : Expr) : Expr := mkAppN t.getAppFn #[ty, e]
  let α := args[0]!
  if p.isAppOfArity ``Bind.bind 6 then
    let pa := p.getAppArgs
    let (a, b, x, f) := (pa[2]!, pa[3]!, pa[4]!, pa[5]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (goalOf a x)
    let hfTy ← withLocalDeclD `a a fun v => do mkForallFVars #[v] (goalOf b (mkApp f v).headBeta)
    let hf ← mkFreshExprSyntheticOpaqueMVar hfTy
    let pf :=
      mkAppN (mkConst ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.bind) #[P, C, a, b, x, f, hx, hf]
    unless ← isDefEq (← inferType pf) t do return none
    g.assign pf
    let (_, hf') ← hf.mvarId!.intro1P
    return some [hx.mvarId!, hf']
  if p.isAppOfArity ``ite 5 then
    let pa := p.getAppArgs
    let hp ← mkFreshExprSyntheticOpaqueMVar (goalOf α pa[3]!)
    let hq ← mkFreshExprSyntheticOpaqueMVar (goalOf α pa[4]!)
    let pf := mkAppN (mkConst ``IsaWitness.Std.Kit.Closure.CS.iteG)
        #[P, C, α, pa[1]!, pa[2]!, pa[3]!, pa[4]!, hp, hq]
    unless ← isDefEq (← inferType pf) t do return none
    g.assign pf
    return some [hp.mvarId!, hq.mvarId!]
  if p.isAppOfArity ``dite 5 then
    let pa := p.getAppArgs
    let c := pa[1]!
    let hpTy ← withLocalDeclD `h c fun v => do
        mkForallFVars #[v] (goalOf α (mkApp pa[3]! v).headBeta)
    let hqTy ← withLocalDeclD `h (mkNot c) fun v => do
        mkForallFVars #[v] (goalOf α (mkApp pa[4]! v).headBeta)
    let hp ← mkFreshExprSyntheticOpaqueMVar hpTy
    let hq ← mkFreshExprSyntheticOpaqueMVar hqTy
    let pf := mkAppN (mkConst ``IsaWitness.Std.Kit.Closure.CS.diteG)
        #[P, C, α, c, pa[2]!, pa[3]!, pa[4]!, hp, hq]
    unless ← isDefEq (← inferType pf) t do return none
    g.assign pf
    let (_, hp') ← hp.mvarId!.intro1P
    let (_, hq') ← hq.mvarId!.intro1P
    return some [hp', hq']

  -- a call of a local join point `jp xs`: the hypothesis whose type ends in a call of that same
  -- `jp`
  if p.getAppFn.isFVar then
    let f := p.getAppFn
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let mut ty := d.type
      while ty.isForall do ty := ty.bindingBody!
      if let some q := ty.getAppArgs.back? then
        if q.getAppFn == f then
          let pf := mkAppN d.toExpr p.getAppArgs
          if ← isDefEq (← inferType pf) t then
            g.assign pf
            return some []
    return none
  -- one-lemma rules by head, applied natively (`MVarId.apply`), binder subgoals introduced
  let (q, isRun) := if p.isAppOf ``ExceptT.run then (p.appArg!.consumeMData, true) else (p, false)
  let some n := q.getAppFn.constName? | return none
  let F (c : Name) : Expr := mkAppN (mkConst c) #[P, C]
  let rule? : Option Expr := if isRun then
      match n with
      | ``Bind.bind => some (F ``IsaWitness.Std.Kit.Closure.CS.bindE)
      | ``Pure.pure => some (F ``IsaWitness.Std.Kit.Closure.CS.pureE)
      | ``ite => some (F ``IsaWitness.Std.Kit.Closure.CS.iteE)
      | ``dite => some (F ``IsaWitness.Std.Kit.Closure.CS.diteE)
      | ``liftM
      | ``MonadLiftT.monadLift
      | ``MonadLift.monadLift => some (F ``IsaWitness.Std.Kit.Closure.CS.monadLiftE)
      | ``ExceptT.lift => some (F ``IsaWitness.Std.Kit.Closure.CS.liftE)
      | ``Functor.map => some (F ``IsaWitness.Std.Kit.Closure.CS.mapE)
      | ``MonadExcept.throw
      | ``MonadExceptOf.throw => some (F ``IsaWitness.Std.Kit.Closure.CS.throwE)
      | ``ArmFull.SailME.throw => some (F ``IsaWitness.Std.Kit.Closure.CS.throwSME)
      | _ => none
    else
      match n with
      | ``ArmFull.readReg
      | ``Sail.ConcurrencyInterfaceV1.PreSail.readReg =>
          some (F ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.readReg)
      | ``ArmFull.sailThrow
      | ``EStateM.throw => some (F ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.throw)
      | ``Pure.pure => some (F ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.pure)
      | ``ArmFull.occLabel
      | ``Sail.ConcurrencyInterfaceV1.PreSail.occLabel =>
          some (F ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.occLabel)
      | ``Sail.ConcurrencyInterfaceV1.PreSail.logEvent =>
          some (F ``IsaWitness.Std.Kit.Closure.CS.ClosedCS.logEvent)
      | ``ArmFull.SailME.run => some (F ``IsaWitness.Std.Kit.Closure.CS.runSME)
      | ``Functor.map => some (F ``IsaWitness.Std.Kit.Closure.CS.mapG)
      | ``Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch =>
          some (F ``IsaWitness.Std.Kit.Closure.CS.sailTryCatchG)
      | ``ArmFull.sailTryCatch => some (F ``IsaWitness.Std.Kit.Closure.CS.armTryCatchG)
      | _ => none
  -- `h ▸ m`: the equality proof is taken from the program (unification would not assign a proof
  -- argument)
  if !isRun && q.isAppOfArity ``Eq.ndrec_symm 6 then
    let pa := q.getAppArgs
    let hm ← mkFreshExprSyntheticOpaqueMVar (goalOf α pa[3]!)
    let pf := mkAppN (F ``IsaWitness.Std.Kit.Closure.CS.ndrecG)
        #[pa[0]!, α, pa[1]!, pa[4]!, pa[3]!, pa[5]!, hm]
    unless ← isDefEq (← inferType pf) t do return none
    g.assign pf
    return some [hm.mvarId!]
  let some rule := rule? | return none
  let st ← saveState
  try
    let gs ← g.apply rule { synthAssignedInstances := false }
    let mut out : List MVarId := []
    for h in gs do
      if ← h.isAssigned then continue
      let mut h' := h
      while (← h'.getType).isForall do
        let (_, h2) ← h'.intro1P
        h' := h2
      -- only property goals may remain (a proof argument left open means unification skipped it)
      unless (← instantiateMVars (← h'.getType)).getAppFn == t.getAppFn do throwError "non-property
          subgoal"
      out := out ++ [h']
    return some out
  catch _ =>
    st.restore
    return none

open Lean Elab Tactic Meta in
/-- One generator step: a direct proof term for the hottest heads, else the one rule the head
    selects (`bttPick`),
whose fallback is the full rule list. -/
elab "btt_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  match ← (try bttDirect g t catch _ => pure none) with
  | some gs => replaceMainGoal gs
  | none => evalTactic (← bttPick t)

/-- The `BttKeep` generator tactic: head-directed steps (`btt_step`) until no rule applies. -/
macro "btt_free" : tactic => `(tactic| repeat' btt_step)

namespace BttAuto
theorem ArmFull.Functions.Hint_Branch : True := trivial
theorem ArmFull.Functions.BranchTo : True := trivial
theorem ArmFull.Functions.BranchToAddr : True := trivial
theorem ArmFull.Functions.BXWritePC : True := trivial
theorem ArmFull.Functions.BranchWritePC : True := trivial
theorem ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate : True := trivial
theorem ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register : True := trivial
end BttAuto
#prop_gen ArmFull.Functions.AArch64_BranchAddr IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.BRBEBranch IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.HaveBRBExt IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.HaveStatisticalProfiling IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.SPEBranch IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.UsingAArch32 IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
#prop_gen ArmFull.Functions.ZeroExtend1 IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto by btt_free
namespace BP
set_option maxRecDepth 100000
theorem hint_Branch (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) : BttKeep
    (Hint_Branch b) :=
  by
  unfold Hint_Branch; btt_free
theorem branchTo {k_N : Nat} (target : BitVec k_N) (b : BranchType) (c : Bool)
    (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchTo target b c) := by
  unfold BranchTo; btt_free
theorem branchToAddr {k_N : Nat} (target : BitVec k_N) (b : BranchType)
    (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchToAddr target b) := by
  unfold BranchToAddr; btt_free
end BP

-- the callees of the remaining parametric functions (each function is last in its callee-first
-- order)
#prop_gen_slice ArmFull.Functions.BXWritePC IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto 0 277 by btt_free
#prop_gen_slice ArmFull.Functions.BranchWritePC IsaWitness.Std.UserView.Btt.BttKeep
    IsaWitness.Std.UserView.Btt.BttAuto 0 276 by btt_free
#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate
    IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto 0 1673 by btt_free
#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register
    IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto 0 1752 by btt_free

namespace BP
set_option maxRecDepth 100000
theorem bxWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BXWritePC a b) := by
  unfold BXWritePC; btt_free
theorem branchWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchWritePC a b) := by
  unfold BranchWritePC; btt_free
theorem branchImm (b : BranchType) (offset : BitVec 64) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_immediate b offset) := by
  unfold execute_aarch64_instrs_branch_unconditional_immediate; btt_free
theorem branchReg (b : BranchType) (m n : Nat) (pac sp keyA : Bool)
    (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_register b m n pac sp keyA) := by
  unfold execute_aarch64_instrs_branch_unconditional_register; btt_free
end BP

/-- `BttAuto.f : ∀ xs, BttKeep (f xs)` for every monadic Sail function reachable from `root`. -/
macro "#btt_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto by
    btt_free)
macro "#btt_gen_stage " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto
    $small $big $stage $part by btt_free)


end IsaWitness.Std.UserView.Btt
