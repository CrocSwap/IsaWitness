/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.PlanNames
import all IsaWitness.Std.UserView.Leak.MaintenanceDecode.Plan
public meta import Lean

/-! # `#maint_decode_names_hb`: `#maint_decode_names` with an explicit heartbeat budget (decision 129, option B)

The same per-function lemma `pfx.f` as `#maint_decode_slice`, for cone functions that exceed `Plan`'s fixed budget
(200k, or 1.6M for its costly list). `Plan` is unchanged. -/

public section
open Lean Elab Command IsaWitness.Std.Kit.Closure
namespace IsaWitness.Std.Leak

elab "#maint_decode_names_hb " limit:num holds:ident pfx:ident " [" names:ident,* "]" " by " tac:tacticSeq : command => do
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  for i in names.getElems do
    let n := i.getId
    unless ← isMonadicFn n do continue
    let lem := pfx.getId.eraseMacroScopes ++ n
    if (← getEnv).contains lem then continue
    let fn : TSyntax `ident := mkCIdent n
    let ln : TSyntax `ident := mkIdent (`_root_ ++ lem)
    let stx ← `(command|
      set_option Elab.async false in
      set_option maxRecDepth 100000 in
      set_option maxHeartbeats $limit:num in
      set_option synthInstance.maxHeartbeats $limit:num in
      set_option synthInstance.maxSize 4096 in
      theorem $ln : prop_stmt% @$fn @$holds := by
        intros
        first | (delta $fn:ident; ev_head WellFounded.Nat.fix) | (delta $fn:ident; ev_head_unary) | unfold $fn:ident
        ($tac)
        done)
    let before := (← get).messages.toList.length
    withEnableInfoTree false (elabCommand stx)
    let msgs := (← get).messages.toList.drop before
    let badAxioms ← if (← getEnv).contains lem then
        liftCoreM do
          let ax ← Lean.collectAxioms lem
          return ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x))
      else pure true
    if msgs.any (·.severity == .error) || badAxioms then failed := failed.push n else ok := ok + 1
  if failed.isEmpty then logInfo m!"budget {limit.getNat}: proved {ok}; failed 0"
  else logError m!"budget {limit.getNat}: proved {ok}; failed {failed.size}: {failed.toList}"

end IsaWitness.Std.Leak
end
