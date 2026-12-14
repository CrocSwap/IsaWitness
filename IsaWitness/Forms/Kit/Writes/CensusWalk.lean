/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Writes.Table
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public meta import Lean

/-!
# `cwk_walk`: O(1) `s3DataLocs` / `censusLocs` fast-path wrapper over `wk_walk` (D1009)

Reuses `Walk.wkExt` (all registered `wk_rule` / `wk_unfold` entries) and adds O(1) fast-path
assignments for `Loc.gpr i ∈ s3DataLocs`, `Loc.z i ∈ s3DataLocs`, `LdstKit.xFp d ⊆ s3DataLocs`
(and the same for `censusLocs`), avoiding repeated `decide` over 75-element lists.
-/

open Lean Meta Elab Tactic
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.Writes.Walk

namespace IsaWitness.Forms.Kit.Writes.CensusWalk
public section

theorem gpr_mem_s3DataLocs (i : Fin 31) : Loc.gpr i ∈ s3DataLocs := by
  unfold s3DataLocs
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))

theorem z_mem_s3DataLocs (i : Fin 32) : Loc.z i ∈ s3DataLocs := by
  unfold s3DataLocs
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))

theorem xFp_sub_s3DataLocs (d : BitVec 5) :
    ∀ l ∈ IsaWitness.Forms.Impl.LdstKit.xFp d, l ∈ s3DataLocs := by
  intro l hl
  unfold IsaWitness.Forms.Impl.LdstKit.xFp at hl
  split at hl
  · simp only [List.mem_singleton] at hl
    subst hl
    exact gpr_mem_s3DataLocs _
  · cases hl

theorem gpr_mem_censusLocs (i : Fin 31) : Loc.gpr i ∈ censusLocs :=
  List.mem_append_left _ (gpr_mem_s3DataLocs i)

theorem z_mem_censusLocs (i : Fin 32) : Loc.z i ∈ censusLocs :=
  List.mem_append_left _ (z_mem_s3DataLocs i)

theorem xFp_sub_censusLocs (d : BitVec 5) :
    ∀ l ∈ IsaWitness.Forms.Impl.LdstKit.xFp d, l ∈ censusLocs :=
  fun l hl => List.mem_append_left _ (xFp_sub_s3DataLocs d l hl)

end

private meta def isS3OrCensus? (ws : Expr) : MetaM (Option Bool) := do
  let e ← whnfCore ws
  if e.isConstOf ``IsaWitness.Std.Cycle.Proof.s3DataLocs then return some true
  if e.isConstOf ``IsaWitness.Std.Cycle.Proof.censusLocs then return some false
  return none

private meta def censusStep (cache : IO.Ref (Std.HashMap Expr Expr)) (wsCache : WsCache)
    (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  -- Fast-path: ∀ l ∈ xFp d, l ∈ s3DataLocs / censusLocs
  if let .forallE _ _ (.forallE _ hc rest _) _ := t then
    if hc.isAppOfArity ``Membership.mem 5 && rest.isAppOfArity ``Membership.mem 5 &&
        hc.getAppArgs[4]! == .bvar 0 && rest.getAppArgs[4]! == .bvar 1 then
      let fp := hc.getAppArgs[3]!
      if !fp.hasLooseBVars then
        let fp' ← exposeFp fp
        if fp'.getAppFn.constName? == some xFpName then
          if let some isS3 ← isS3OrCensus? rest.getAppArgs[3]! then
            let lem := if isS3 then ``xFp_sub_s3DataLocs else ``xFp_sub_censusLocs
            let pf := mkApp (mkConst lem) fp'.appArg!
            if ← isDefEq (← inferType pf) t then
              g.assign pf
              return []
  -- Fast-path: Loc.gpr i / Loc.z i ∈ s3DataLocs / censusLocs
  if t.isAppOf ``Membership.mem && t.getAppArgs.size == 5 then
    let args := t.getAppArgs
    let el := args[4]!
    if let some isS3 ← isS3OrCensus? args[3]! then
      let el' ← whnfD el
      if el'.isAppOf `IsaWitness.Std.Loc.gpr then
        let lem := if isS3 then ``gpr_mem_s3DataLocs else ``gpr_mem_censusLocs
        let pf := mkApp (mkConst lem) el'.appArg!
        if ← isDefEq (← inferType pf) t then g.assign pf; return []
      if el'.isAppOf `IsaWitness.Std.Loc.z then
        let lem := if isS3 then ``z_mem_s3DataLocs else ``z_mem_censusLocs
        let pf := mkApp (mkConst lem) el'.appArg!
        if ← isDefEq (← inferType pf) t then g.assign pf; return []
  step cache wsCache g

public section
syntax (name := cwk_walk) "cwk_walk" : tactic

@[tactic cwk_walk] meta def elabCwkWalk : Tactic := fun _ => do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let wsCache ← IO.mkRef ({} : Std.HashMap Expr (Std.HashMap Expr Expr))
  let mut pending := [← getMainGoal]
  let mut fuel := 40000
  while !pending.isEmpty do
    if fuel == 0 then throwError "cwk_walk: step budget exhausted"
    fuel := fuel - 1
    let g :: rest := pending | break
    if ← g.isAssigned then
      pending := rest
      continue
    let next ← censusStep cache wsCache g
    pending := next ++ rest
  setGoals []
end

end IsaWitness.Forms.Kit.Writes.CensusWalk
