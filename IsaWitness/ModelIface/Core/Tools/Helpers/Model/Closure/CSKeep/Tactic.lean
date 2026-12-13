module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.CSKeep, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CS.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.CS

open Lean Elab Tactic Meta in
/-- Like `ev_known`, but synthesizes implicit/instance arguments (e.g. `[ForArch]`) via `mkAppM`. -/
elab "ev_known_cs_inst " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← IsaWitness.Std.Kit.Closure.goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let lem := pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let pf ← mkAppM lem p.getAppArgs
  unless ← isDefEq (← inferType pf) t do throwError "lemma type mismatch for {n}"
  g.assign pf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Generalize value-level `let`s and beta-redexes without substituting records (D880/D889). -/
elab "ev_abs_cs_let_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← IsaWitness.Std.Kit.Closure.goalProgram t
  let goalOf (e : Expr) : Expr :=
    let p0_ := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0_)
  match p with
  | .letE nm ty v b _ =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program let"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | .app (.lam nm ty b _) v =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program beta"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | _ => throwError "not value let or beta"

set_option hygiene false in
/-- Close a `CsKeep` goal over the ArmFull constructs, primitives (no `choose`) and generated callee
lemmas. -/
macro "cs_free" : tactic => `(tactic| repeat' (first
  | ev_abs_cs_let_beta
  | cs_heads IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact
       IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | ev_known_cs_inst IsaWitness.Std.Kit.Closure.CS.CsAuto
  | cs_prims IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

set_option hygiene false in
/-- `CsAuto.f : ∀ xs, CsKeep (f xs)` for every monadic Sail function reachable from `root`. -/
macro "#cs_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto
      by cs_free)

set_option hygiene false in
/-- `#cs_gen` over positions `[lo, hi)` of the callee-first order. -/
macro "#cs_gen_slice " root:ident lo:num hi:num : command =>
  `(#prop_gen_slice $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto
      $lo $hi by cs_free)

set_option hygiene false in
/-- Part `part` of stage `stage` of `#prop_gen_plan root small big` for `CsKeep` (parallel
generation). -/
macro "#cs_gen_stage " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto
      $small $big $stage $part by cs_free)

end IsaWitness.Std.Kit.Closure.CS
end
