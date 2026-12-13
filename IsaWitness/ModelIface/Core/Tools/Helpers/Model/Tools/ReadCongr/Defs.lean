/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public meta import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import ArmFull
public import Lean
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public meta import Lean

@[expose] public noncomputable section

-- CORE: read congruence of a driven decision tree. `read_congr name : spec` takes a
-- `drive_interface` spec `∀ .. s .., f .. s = T s` and proves that a successful value of `f .. a`
-- is a successful value of `f .. b` whenever `a` and `b` agree on the state fields the tree reads
-- (outside result states). The read set is collected from the tree; the proof rewrites the read
-- fields and walks both trees in lockstep with the lemmas below (`ite` / `dite` / recursor splits /
-- leaves). Every emitted theorem is checked by the kernel.

open Lean Meta Elab Command

namespace IsaWitness.Std.Kit.Tools.ReadCongr
set_option autoImplicit false



/-- Read fields of a state after one register write: projections through the written structure and
bank maps. -/
macro "reg_read_eq" : tactic
    => `(tactic| first | rfl | simp [Sail.ConcurrencyInterfaceV1.RegisterRef.set,
  Sail.ConcurrencyInterfaceV1.RegisterRef.get, ArmFull.Regs.ref_BitVec_1,
      ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16, ArmFull.Regs.ref_BitVec_2,
          ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4, ArmFull.Regs.ref_BitVec_56,
              ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8, ArmFull.Regs.ref_Bool,
                  ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int, ArmFull.Regs.ref_Option_InterruptID,
                      ArmFull.Regs.ref_Signal, ArmFull.Regs.ref_Vector_BitVec_32_16,
                          ArmFull.Regs.ref_Vector_BitVec_32_31, ArmFull.Regs.ref_Vector_BitVec_32_4,
                              ArmFull.Regs.ref_Vector_BitVec_64_16,
                                  ArmFull.Regs.ref_Vector_BitVec_64_32,
                                      ArmFull.Regs.ref_Vector_BitVec_64_4,
                                          ArmFull.Regs.ref_Vector_BitVec_64_64,
                                              ArmFull.Regs.ref_Vector_BitVec_64_7,
                                                  ArmFull.Regs.ref_Vector_Bool_32,
                                                      Sail.ConcurrencyInterfaceV1.RegMap.set])

/-- `e` is a projection chain rooted at `s` (structure projections, register reads, bank lookups).
-/
meta partial def chainRoot? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isFVar then return some e
  if let .proj _ _ b := e then return ← chainRoot? b
  if e.isAppOf ``Sail.ConcurrencyInterfaceV1.RegisterRef.get && e.getAppNumArgs ≥ 1 then
    return ← chainRoot? e.getAppArgs.back!
  let .const f _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? f | return none
  let args := e.getAppArgs
  let some b := args[info.numParams]? | return none
  chainRoot? b

/-- Maximal projection chains rooted at `s`, outside the state position of result leaves. -/
meta partial def readSet (s : Expr) (e : Expr) : StateT (Array Expr) MetaM Unit := do
  let e := e.consumeMData
  if e.isAppOfArity ``EStateM.Result.ok 5 || e.isAppOfArity ``EStateM.Result.error 5 then
    return ← readSet s e.appFn!.appArg!
  if !e.containsFVar s.fvarId! then return
  if e == s then throwError "read-congr: the tree uses the whole state outside a result state"
  if let some r ← chainRoot? e then
    if r == s then
      unless (← get).contains e do modify (·.push e)
      return
  match e with
  | .app f a => readSet s f; readSet s a
  | .lam n t b bi | .forallE n t b bi =>
    readSet s t
    withLocalDecl n bi t fun x => readSet s (b.instantiate1 x)
  | .letE n t v b _ =>
    readSet s t; readSet s v
    withLocalDeclD n t fun x => readSet s (b.instantiate1 x)
  | .proj _ _ b => readSet s b
  | .mdata _ b => readSet s b
  | _ => pure ()

/-- Split `g` along the disjunction hypothesis `h` (nested `∨` to the right). -/
meta partial def splitOrs (g : MVarId) (h : FVarId) : MetaM (Array (MVarId × FVarId)) := do
  let ty ← whnfR (← g.withContext h.getType)
  unless ty.isAppOfArity ``Or 2 do return #[(g, h)]
  let subs ← g.cases h
  let mut out := #[]
  for sub in subs do
    let some f := sub.fields[0]? | continue
    out := out ++ (← splitOrs sub.mvarId f.fvarId!)
  return out

/-- Rewrite `g` with the case hypothesis `h` only (and `if` / `dite` reduction): the branches `h`
decides go, the
rest of the tree keeps its shape. `none` when that closes the goal. -/
meta def prune (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := g.withContext do
  try
    let mut thms : SimpTheorems := {}
    for n in [``ite_true, ``ite_false, ``dite_true, ``dite_false, ``not_true_eq_false,
        ``not_false_eq_true] do
      thms ← thms.addConst n
    thms ← thms.add (.fvar h) #[] (mkFVar h)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simpTarget g ctx #[← Simp.getSimprocs]
    return r
  catch _ => return some g

/-- An oracle read: a draw or a projection of the choice fields. -/
meta def mentionsOracle (e : Expr) : Bool :=
  (e.find? fun e => e.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ||
    e.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc).isSome

/-- Reduce projections of structure literals (`{ regs := r, .. }.choiceState` to its field): a draw
reads only the
choice fields of the state literal it is given; without this the literal's `regs` looks like a
whole-state read. -/
meta def reduceProjCtor (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let .const f _ := e.getAppFn | return .continue
    let some info ← getProjectionFnInfo? f | return .continue
    let args := e.getAppArgs
    unless args.size == info.numParams + 1 do return .continue
    let str := args[info.numParams]!.consumeMData
    let .const c _ := str.getAppFn | return .continue
    unless c == info.ctorName do return .continue
    let some field := str.getAppArgs[info.numParams + info.i]? | return .continue
    return .done field)

/-- `st` with its `regs` field replaced. -/
meta def withRegs (st newRegs : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType st)
  let .const sn us := ty.getAppFn | throwError "read-congr: the state is not a structure"
  let env ← getEnv
  let ctor := getStructureCtor env sn
  let mut out := ty.getAppArgs
  for f in getStructureFields env sn do
    out := out.push (← if f == `regs then pure newRegs else mkProjection st f)
  return mkAppN (mkConst ctor.name us) out

/-- `src = dst` for a read field of a state and the same state after a register write, or none. -/
meta def readEq? (src dst : Expr) : TermElabM (Option Expr) := do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq src dst)
  let tac ← `(tactic| reg_read_eq)
  try
    let rem ← Term.withoutErrToSorry (Lean.Elab.Tactic.run goal.mvarId!
                (Lean.Elab.Tactic.evalTactic tac))
    unless rem.isEmpty do return none
    let p ← instantiateMVars goal
    if p.hasSorry || p.hasMVar then return none
    return some p
  catch _ => return none

/-- A read chain rooted at the oracle (`choiceState`, `choiceOcc`). -/
meta def isOracleChain (s c : Expr) : Bool :=
  (c.find? fun e =>
    (e.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ||
      e.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc) && e.appArg! == s).isSome

syntax (name := readCongrCmd) "read_congr " ident " : " ident (&" writes " term)?
                  (&" dropping" &" choice")? : command
end IsaWitness.Std.Kit.Tools.ReadCongr
