module
public import Lean
public section
/-!
# IsaWitness.ModelIface.Core.Tools.ShimFact ([T], generic; l6-2, D617/D693)

`shim_fact v10Name := Class.field` declares the theorem `v10Name` with exactly the type of the
class field's projection (`∀ .. [self : Class], stmt`), proved by the projection. Ported proofs
then cite the v10 name unchanged and receive the class as an instance argument. The statement is
taken from the class, never retyped, so a generator can emit one line per row of
`modelfacts-fields.tsv`. Imports Lean only.
-/
namespace IsaWitness.ModelIface.Core.Tools.ShimFact
open Lean Elab Command

/-- `shim_fact v10Name := Class.field`: theorem `v10Name` := the projection `Class.field`. -/
syntax (name := shimFact) "shim_fact " ident " := " ident : command

@[command_elab shimFact] meta def elabShimFact : CommandElab := fun stx => do
  let target := stx[1].getId
  let field ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let info ← getConstInfo field
  unless ← liftTermElabM (Meta.isProp info.type) do
    throwError "shim_fact: {field} is not a proof"
  if (← getEnv).contains target then
    throwError "shim_fact: {target} is already declared"
  let lps := info.levelParams
  liftCoreM <| addDecl (.thmDecl { name := target, levelParams := lps, type := info.type,
                                   value := mkConst field (lps.map mkLevelParam) })

end IsaWitness.ModelIface.Core.Tools.ShimFact
