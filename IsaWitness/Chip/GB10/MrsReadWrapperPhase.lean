/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadPhaseDispatcher
public import IsaWitness.Chip.GB10.MrsReadWrapperQueries
public import IsaWitness.Chip.GB10.MrsReadDebugPhase
import all IsaWitness.Chip.GB10.MsrWriteWrapperRules
import all IsaWitness.Std.Forms.System.Registers
import Lean

public section
open Lean Meta Elab Command Term
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000

/-- Name the continuation of each source join point so Lean checks each proof independently. -/
private meta partial def factorRead (e : Expr) (locals : Array Expr) (count : IO.Ref Nat) : MetaM Expr := do
  let recurse := fun x => factorRead x locals count
  match e with
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun x => do
      let result ← factorRead (body.instantiate1 x) (locals.push x) count
      mkLambdaFVars #[x] result
  | .letE n ty value body _ =>
    let value ← recurse value
    if ty.isForall && n.toString.contains "__do_jp" then
      let idx ← count.get
      count.set (idx + 1)
      let name := `IsaWitness.Chip.GB10.MsrPhase.ReadParts ++ Name.mkSimple s!"part{idx}"
      let fv := (collectFVars {} value).fvarSet
      let used := locals.filter fun x => fv.contains x.fvarId!
      let val ← mkLambdaFVars used value
      let typ ← inferType val
      addDecl (.defnDecl { name, levelParams := [], type := typ, value := val, hints := .regular 1, safety := .safe })
      withLocalDeclD n ty fun x => do
        let rest ← factorRead (body.instantiate1 x) (locals.push x) count
        return .letE n ty (mkAppN (mkConst name) used) (rest.abstract #[x]) false
    else
      withLocalDeclD n ty fun x => do
        let rest ← factorRead (body.instantiate1 x) (locals.push x) count
        return .letE n ty value (rest.abstract #[x]) false
  | .app f x => return mkApp (← recurse f) (← recurse x)
  | .mdata md x => return .mdata md (← recurse x)
  | .proj n i x => return .proj n i (← recurse x)
  | _ => return e

run_cmd liftTermElabM do
  let source ← getConstInfoDefn ``AArch64_SysRegRead
  let seq ← IO.mkRef 0
  let result ← factorRead source.value #[] seq
  let root := `IsaWitness.Chip.GB10.MsrPhase.ReadParts.wrapper
  addDecl (.defnDecl { name := root, levelParams := [], type := source.type, value := result, hints := .regular 1, safety := .safe })
  logInfo m!"MRS wrapper has {← seq.get} source join points"

private theorem source_parts_eq (op0 op1 crn crm op2 t : Int) :
    AArch64_SysRegRead op0 op1 crn crm op2 t = ReadParts.wrapper op0 op1 crn crm op2 t := rfl
open Lean Elab Tactic in
local elab "mrs_read_pair" : tactic => withMainContext do
  let goal := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  guard (goal.getAppFn.isConstOf ``KeepsME)
  let program := goal.getAppArgs.back!.consumeMData
  guard (program.getAppFn.isConstOf ``Bind.bind)
  let args := program.getAppArgs
  let lhs := args[args.size - 2]!.consumeMData
  guard ([``liftM, ``MonadLiftT.monadLift, ``MonadLift.monadLift].contains (lhs.getAppFn.constName?.getD .anonymous))
  let name := lhs.getAppArgs.back!.consumeMData.getAppFn.constName?
  let receipt ← if name == some ``DBGDSCRint_read then `(rxInt_keeps)
    else if name == some ``DBGDSCRext_read then `(rxExt_keeps)
    else if name == some ``EDSCR_read then `(rxEdscr_keeps)
    else failure
  let cont := args.back!.consumeMData
  guard cont.isLambda
  if cont.bindingBody!.consumeMData.getAppFn.isConstOf ``Bind.bind then
    evalTactic (← `(tactic| refine liftedPair_bind _ _ _ $receipt (fun _ => ?_)))
  else
    evalTactic (← `(tactic| exact liftedPair _ _ $receipt))


local macro "mrs_source_steps" : tactic => `(tactic| repeat' first
  | ev_known IsaWitness.Chip.GB10.MsrPhase.ReadProofs
  | mrs_read_pair
  | (ev_head AArch64_AutoGen_SysRegRead; exact readDispatcher _ _ _ _ _ _ _)
  | msr_source_cut)

local elab "#mrs_piece " piece:ident : command => liftTermElabM do
  let n ← resolveGlobalConstNoOverload piece
  let info ← getConstInfoDefn n
  let goal ← forallTelescope info.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``KeepsME #[mkAppN (mkConst n) xs])
  let c := mkCIdent n
  let pf ← elabTermEnsuringType (← `(by intros; unfold $c; mrs_source_steps)) goal
  synthesizeSyntheticMVarsNoPostponing
  addDecl (.thmDecl { name := `IsaWitness.Chip.GB10.MsrPhase.ReadProofs ++ n, levelParams := [], type := goal, value := ← instantiateMVars pf })

open Lean Elab Command in
run_cmd do
  let mut index := 0
  repeat
    let name := `IsaWitness.Chip.GB10.MsrPhase.ReadParts ++ Name.mkSimple s!"part{index}"
    unless (← getEnv).contains name do break
    elabCommand (← `(command| #mrs_piece $(mkCIdent name)))
    index := index + 1

/-- All MRS counter checks, the actual dispatch, side effects and post-read adjustments preserve the cycle. -/
theorem sysRegRead_phase (op0 op1 crn crm op2 t : Int) : Keeps (AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  rw [source_parts_eq]
  unfold ReadParts.wrapper
  apply msr_runSME
  mrs_source_steps

theorem mrsExecute_phase (x : Forms.System.Mrs.Fields) : Keeps (Forms.System.Mrs.execute x) :=
  sysRegRead_phase _ _ _ _ _ _


end IsaWitness.Chip.GB10.MsrPhase
end
