/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.RegisterAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 1800000

public section

theorem wholeRead {α : Type} {reads : List Loc} (l : Loc) (r : RegisterRef Regs α)
    (mem : l ∈ reads) (getCopy : ∀ a b, r.get (l.copy a b) = r.get a) :
    ActionRequires reads (readReg r : SailM α) := by
  refine (actionRequires_closed reads).readReg r (fun a b h => ?_)
  have eq := congrArg r.get (h l mem)
  rw [getCopy] at eq
  exact eq

private theorem agreeCopy {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb

theorem wholeWrite {α : Type} {reads : List Loc} (l : Loc) (r : RegisterRef Regs α)
    (v : α) (unique : ∀ x, overlap l x = true → x = l)
    (setCopy : ∀ a b, l.copy (r.set v a) b = r.set v b) :
    ActionRequires reads (writeReg r v : SailM PUnit) := by
  unfold ActionRequires
  intro V _ s t agree hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have h := agreeCopy (r.set v s.regs) unique agree
  simpa only [setCopy] using h

theorem pstateRead {reads : List Loc}
    (mem : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ reads) :
    ActionRequires reads (readReg Register.PSTATE : SailM ProcState) :=
  (actionRequires_closed reads).readReg _ (fun _ _ h => allPstate_agree h mem)

theorem pstateWrite {reads : List Loc} (p : ProcState) :
    ActionRequires reads (writeReg Register.PSTATE p : SailM PUnit) := by
  unfold ActionRequires
  intro V _ s t agree hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have eq := congrArg (fun r : Regs => { r with PSTATE := p }) (agree l hl)
  cases l <;> try (first | exact eq | rfl)
  case pstate f => cases f <;> rfl
  case field f => cases f <;> exact eq

end

open Lean Elab Tactic Meta in
private meta def regLoc (ref : Expr) : TacticM (TSyntax `term) := do
  let some reg := ref.getAppFn.constName? | throwError "register reference is not a named register"
  unless (`ArmFull.Register).isPrefixOf reg do throwError
  "register reference is not a model register"
  let info ← getConstInfoDefn reg
  if let some bank := info.value.getAppFn.constName? then
    if bank == `ArmFull.Regs.ref_gpr then
      let some ix := (String.ofList (reg.getString!.toList.drop 1)).toNat? |
        throwError "GPR reference is not a literal row: {reg}"
      let n : TSyntax `num := ⟨Syntax.mkNumLit (toString ix)⟩
      return ← `(term| IsaWitness.Std.Loc.gpr ⟨$n:num, by decide⟩)
    if bank.getPrefix == `ArmFull.Regs && bank.getString!.startsWith "ref_" then
      let loc := mkIdent
          (Name.str `IsaWitness.Std.Loc ("b" ++ String.ofList (bank.getString!.toList.drop 4)))
      let some key := info.value.getAppArgs.back?.bind Expr.constName? |
        throwError "register bank has no concrete key for {reg}"
      return ← `(term| $loc $(mkIdent key))
  let field := mkIdent (Name.str `IsaWitness.Std.RField reg.getString!)
  `(term| IsaWitness.Std.Loc.field $field)

open Lean Elab Tactic Meta in
/-- Discharge a named raw read or write using its typed location in the working footprint. -/
elab "raw_register_with" " pstate_subset " subset:term " resolving " membership:tacticSeq : tactic
    => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, isRun) ← goalProgram target
  if isRun then throwError "raw register action under an ExceptT wrapper"
  let head := action.getAppFn
  let args := action.getAppArgs
  if head.isConstOf ``ArmFull.readReg || head.isConstOf ``PreSail.readReg then
    let ref := args.back!
    if ref.isConstOf ``Register.PSTATE then
      evalTactic (← `(tactic| exact pstateRead $subset))
    else
      let loc ← regLoc ref
      evalTactic (← `(tactic| exact wholeRead $loc _ (by $membership) (fun _ _ => by first
          | rfl
          | simp [Loc.copy, Regs.ref_gpr])))
  else if head.isConstOf ``ArmFull.writeReg || head.isConstOf ``PreSail.writeReg then
    let ref := args[args.size - 2]!
    if ref.isConstOf ``Register.PSTATE then
      evalTactic (← `(tactic| exact pstateWrite _))
    else
      let loc ← regLoc ref
      -- For the concrete field, bank and GPR locations from regLoc, overlap reduces to BEq.
      -- Avoid splitting on every constructor of the other location at each raw write.
      evalTactic (← `(tactic| exact wholeWrite $loc _ _
        (fun _ h => (eq_of_beq h).symm)
        (fun _ _ => by first | rfl | simp [Loc.copy, Regs.ref_gpr])))
  else throwError "not a raw register action"

macro "raw_register" " pstate_subset " subset:term : tactic =>
  `(tactic| raw_register_with pstate_subset $subset resolving decide)

end IsaWitness.Std.UserView.RegisterAgreement
