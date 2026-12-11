/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Entry.Internal.PhysicalSErrorSurvey
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkNoUser
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkPhysicalNoUser
import all IsaWitness.Std.Kit.Tools.NoUser

public section
open Lean Meta Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.ExceptionSErrorAgreement

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def nonSError (e : exception) : Prop := IsSError e = false

private theorem nonSError_of_noUser {α : Type} (a : SailM α) (h : NoUser a) :
    NoUserBut nonSError a := fun s e t returned => (h s e t returned).elim

private theorem survey_nonSError (iesb : Bool) :
    NoUserBut nonSError (TakeUnmaskedPhysicalSErrorInterrupts iesb) :=
  nonSError_of_noUser _ (physicalSError_noUser iesb)

private theorem memRead_nonSError (d : AddressDescriptor) (n : Nat) (a : AccessDescriptor)
    (i : Option TranslationInfo) : NoUserBut nonSError (PhysMemRead d n a i) :=
  nonSError_of_noUser _ (CacheWalk.physicalRead_noUser d n a i)

private theorem memWrite_nonSError (d : AddressDescriptor) (n : Nat) (a : AccessDescriptor)
    (i : Option TranslationInfo) (v : BitVec (8 * n)) : NoUserBut nonSError (PhysMemWrite d n a i v) :=
  nonSError_of_noUser _ (CacheWalk.physicalWrite_noUser d n a i v)

private theorem descriptor_nonSError (ee : BitVec 1) (d : AddressDescriptor) (a : AccessDescriptor)
    (f : FaultRecord) (n : Nat) (i : TranslationInfo) :
    NoUserBut nonSError (FetchDescriptor ee d a f n i) :=
  nonSError_of_noUser _ (CacheWalk.fetchDescriptor_noUser ee d a f n i)

private theorem fullTranslate_nonSError (va : BitVec 64) (a : AccessDescriptor) (aligned : Bool) :
    NoUserBut nonSError (AArch64_FullTranslate va a aligned) :=
  nonSError_of_noUser _ (CacheWalk.fullTranslate_noUser va a aligned)

def earlyNonSErrorThrow (ρ β : Type) (e : exception) (_h : nonSError e) : SailME ρ β :=
  (ArmFull.sailThrow e : SailM (Except (EE ρ) β))

theorem earlyNonSErrorThrow_closed (ρ β : Type) (e : exception) (h : nonSError e) :
    NoUserEBut nonSError (earlyNonSErrorThrow ρ β e h) := by
  constructor
  · intro s u t eq
    change EStateM.Result.error (Sail.Error.User e) s = EStateM.Result.error (.User u) t at eq
    cases eq
    exact h
  · intro s u t eq
    cases eq

private meta def explicitNonSErrorThrows (body : Expr) : MetaM Expr :=
  Meta.transform body (pre := fun a => do
    unless a.isAppOfArity ``ArmFull.sailThrow 2 do return .continue
    let xs := a.getAppArgs
    let result ← whnfR xs[0]!
    unless result.isAppOfArity ``Except 2 do return .continue
    let error ← whnfR result.getAppArgs[0]!
    unless error.isAppOfArity ``Sum 2 do return .continue
    let e := xs[1]!
    let ok ← mkEqRefl (mkConst ``Bool.false)
    unless ← isDefEq (← inferType ok) (mkApp (mkConst ``nonSError) e) do
      throwError "Cannot certify an early throw of {← ppExpr e}"
    let replacement := mkAppN (mkConst ``earlyNonSErrorThrow)
      #[error.getAppArgs[1]!, result.getAppArgs[1]!, e, ok]
    unless ← isDefEq a replacement do throwError "Unexpected outer throw type"
    return .done replacement)

/-- Walk the actual model action, reusing kernel-checked exception-channel
receipts for physical polls and memory. The early form makes architectural
throws explicit in the outer channel of an early-return block. -/
elab "#system_nonserror " fn:ident early:(" early")? : command => do
  let root ← resolveGlobalConstNoOverload fn
  let stem := `IsaWitness.Std.UserView.Decode.SystemNoSError
  let auxPrefix := stem ++ `_nu
  liftTermElabM do
    let env ← getEnv
    let pred := mkConst ``nonSError
    let base : _root_.Std.HashMap Name Name := {}
    let base := base.insert ``PhysMemRead ``memRead_nonSError
    let base := base.insert ``PhysMemWrite ``memWrite_nonSError
    let base := base.insert ``FetchDescriptor ``descriptor_nonSError
    let base := base.insert ``TakeUnmaskedPhysicalSErrorInterrupts ``survey_nonSError
    let base := base.insert ``AArch64_FullTranslate ``fullTranslate_nonSError
    let cache ← IO.mkRef <| env.constants.fold (init := base) fun acc n _ =>
      if auxPrefix.isPrefixOf n then acc.insert (n.replacePrefix auxPrefix .anonymous) n
      else acc
    let decl ← getConstInfo root
    forallBoundedTelescope decl.type (some decl.type.getForallArity) fun xs _ => do
      let action := mkAppN (mkConst root) xs
      let expected ← judgeType pred action
      let proof ← if early.isSome then do
        let .defnInfo definition := decl | throwError "Expected a model definition"
        let body ← explicitNonSErrorThrows (mkAppN definition.value xs).headBeta
        proveCore cache stem pred body #[(mkConst ``earlyNonSErrorThrow, mkConst ``earlyNonSErrorThrow_closed)]
      else
        proveCore cache stem pred action #[]
      let ty ← mkForallFVars xs expected
      let term ← mkLambdaFVars xs (← instantiateMVars proof)
      if term.hasMVar || term.hasFVar || term.hasSorry then throwError "Incomplete source proof for {root}"
      let name := if early.isSome then auxPrefix ++ root else stem ++ root
      addDecl (.thmDecl {name, levelParams := [], type := ty, value := term})
      logInfo m!"{name}"
end IsaWitness.Std.UserView.Decode
end
