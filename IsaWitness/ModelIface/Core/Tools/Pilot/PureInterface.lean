/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Lean
public meta import Lean

public section
meta section
-- CORE: IsaWitness.Std.Kit.Pilot.PureInterface is meta-level tool code (pure_interface /
-- skeleton_interface emitters), not a proof about ArmFull; every emitted declaration is
-- kernel-checked. Mechanism role.
/-! IsaWitness.Std.Kit.Pilot.PureInterface (env, lever 1): `pure_interface S : fun args => F args`
for PURE model functions.
Delta-expands ArmFull.Functions definitions (incl. their matchers) in the body until none remain,
beta/zeta-reduces,
and emits `S : ∀ args, F args = <model-free expression>`, proved by `rfl` (kernel-checked
definitional unfolding).
Refuses when a model constant remains (e.g. a recursive or opaque definition). -/
open Lean Meta Elab Command Term

namespace IsaWitness.Std.Kit.Pilot.PureInterface

def isModel (n : Name) : Bool := (`ArmFull.Functions).isPrefixOf n

partial def expandModel (e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then return e
  let e' ← deltaExpand e isModel
  let e' ← zetaReduce (← Core.betaReduce e')
  if e' == e then return e else expandModel e' (fuel - 1)

syntax (name := pureIfaceCmd) "pure_interface " ident " : " term : command

@[command_elab pureIfaceCmd] def elabPureInterface : CommandElab := fun stx => do
  let `(pure_interface $si:ident : $t:term) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ si.getId
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    lambdaTelescope e fun xs body => do
      let nf ← expandModel body 64
      let left := nf.getUsedConstants.filter isModel
      unless left.isEmpty do
        throwError "pure_interface {name}: model constants remain after expansion: {left}"
      let ty ← mkForallFVars xs (← mkEq body nf)
      let pf ← mkLambdaFVars xs (← mkEqRefl body)
      addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })
      logInfo m!"interface {name}: form=pure-value (model-free RHS)"


/-! `skeleton_interface S : fun args => F args` (per-class / per-stage skeleton): delta-expand ONLY
`F`
and its own auxiliary definitions (`F.match_N`, ...): matchers unfold to if/dite chains (literal
patterns) or casesOn
(constructor patterns). Callees stay as NAMED calls, lets are kept. Emits `S : F args = <body>` by
rfl and refuses if
any of F's own matchers / aux constants remain. -/
partial def expandOwn (root : Name) (e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then return e
  -- also any model MATCHER (Lean reuses identical matchers across declarations, e.g.
  -- decode_ldr_imm_gen...match_1)
  let isMatcherName (n : Name) : Bool := match n with
    | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn" || s.startsWith "_proof"
    | _ => false
  let own (n : Name) : Bool := n == root || root.isPrefixOf n || (isModel n && isMatcherName n)
  let e' ← deltaExpand e own
  -- deltaExpand leaves theorem constants opaque. Inline only the selected
  -- model auxiliaries' checked proof bodies; named callee data stays opaque.
  let e' ← Lean.Meta.transform e' (post := fun x => do
    let .const n us := x | return .continue
    unless own n do return .continue
    let .thmInfo info ← getConstInfo n | return .continue
    return .done (info.value.instantiateLevelParams info.levelParams us))
  let e' ← Core.betaReduce e'
  if e' == e then return e else expandOwn root e' (fuel - 1)

/-- v13: re-express lowered sparse-match else-proofs so their TYPE is the binder type up to
unfolding Nat.hasNotBit. -/
def fixSparseProofs (e : Expr) : MetaM (Expr × Nat) := do
  let count ← IO.mkRef 0
  let e' ← Lean.Meta.transform e (post := fun x => do
    let .app f a := x | return .continue
    unless a.isAppOf ``Nat.ne_of_beq_eq_false do return .continue
    let fty ← whnf (← inferType f)
    let .forallE _ d _ _ := fty | return .continue
    unless d.isAppOfArity ``Nat.hasNotBit 2 do return .continue
    let N := d.appFn!.appArg!
    let idx := d.appArg!
    let iv ← withTransparency .all (whnf idx)
    let some i ← (evalNat iv).run | return .continue
    let bitOf (k : Expr) : Expr := mkApp2 (mkConst ``Nat.land) (mkNatLit 1)
                                     (mkApp2 (mkConst ``Nat.shiftRight) N k)
    let h := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool)
               (mkApp2 (mkConst ``Nat.beq) (bitOf (mkNatLit i)) (mkNatLit 1))
    let pf := mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) (bitOf idx) (mkNatLit 1) h
    count.modify (· + 1)
    return .done (mkApp f pf))
  return (e', ← count.get)

syntax (name := skelIfaceCmd) "skeleton_interface " ident " : " term : command

@[command_elab skelIfaceCmd] def elabSkeletonInterface : CommandElab := fun stx => do
  let `(skeleton_interface $si:ident : $t:term) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ si.getId
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    lambdaTelescope e fun xs body => do
      let .const root
          _ := body.getAppFn
                 | throwError "skeleton_interface {name}: body must be a model function application"
      let nf ← expandOwn root body 32
      let (nf, nSparse) ← fixSparseProofs nf
      if nSparse > 0 then logInfo m!"interface {name}: {nSparse} sparse-match else-proofs \
          re-expressed (literal ctor index)"
      let isMatcherName (n : Name) : Bool := match n with
        | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn" || s.startsWith
                        "_proof"
        | _ => false
      let left := nf.getUsedConstants.filter (fun c => c == root || root.isPrefixOf c ||
                                                         (isModel c && isMatcherName c))
      unless left.isEmpty do
        throwError "skeleton_interface {name}: own constants remain after expansion: {left}"
      let calls := (nf.getUsedConstants.filter isModel).toList.eraseDups
      let ty ← mkForallFVars xs (← mkEq body nf)
      let pf ← mkLambdaFVars xs (← mkEqRefl body)
      addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })
      logInfo m!"interface {name}: form=skeleton named-calls={calls.length}: {calls}"

end IsaWitness.Std.Kit.Pilot.PureInterface

end
