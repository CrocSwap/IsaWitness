/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDcZvaMaintenance
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
public meta import Lean

public section
open Lean Elab Command IsaWitness.Std.Kit.Closure
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Keep the actual A64 decode call cone up to the two maintenance event primitives.
Guarded event proofs still check every retained call and reject any missed emitter. -/
private meta def maintDecoderCone : CommandElabM (Array Name) := do
  let env ← getEnv
  let order := callOrder env `ArmFull.Functions.__DecodeA64
  let mut blocked : NameSet := {}
  let mut kept := #[]
  for name in order do
    let some (.defnInfo info) := env.find? name | continue
    let sources := info.value.getUsedConstants
    if sources.any fun n => blocked.contains n || n.getString! == "sail_cache_op" || n.getString! == "sail_tlbi" then
      blocked := blocked.insert name
    else if ← isMonadicFn name then
      kept := kept.push name
  return kept

open Lean Elab Meta in
private meta def propGenNamesBudgeted (label : MessageData) (names : Array Name) (holds pfx : Ident)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  -- PROP_GEN_SLOW_MS=<ms>: print each function's start and any that takes at least <ms> (stderr, live)
  let slowMs? := (← IO.getEnv "PROP_GEN_SLOW_MS").bind String.toNat?
  for n in names do
    unless ← isMonadicFn n do continue
    let lem := pfx.getId.eraseMacroScopes ++ n
    if (← getEnv).contains lem then continue
    let fn : TSyntax `ident := mkCIdent n
    let ln : TSyntax `ident := mkIdent (`_root_ ++ lem)
    let costly := ["AArch64_IMPDEFResets", "ResetControlRegisters", "AArch32_ResetControlRegisters",
      "AArch32_TakeReset", "AArch64_ResetControlRegisters", "AArch64_TakeReset",
      "TakeReset", "AArch64_SysRegWrite"].contains n.getString!
    let limit := Syntax.mkNumLit (if costly then "1600000" else "200000")
    let stx ← `(command|
      set_option Elab.async false in
      set_option maxRecDepth 100000 in
      set_option maxHeartbeats $limit:num in
      set_option synthInstance.maxHeartbeats $limit:num in
      set_option synthInstance.maxSize 4096 in
      theorem $ln : prop_stmt% @$fn @$holds := by
        intros
        -- a well-founded definition (`f._unary`): expand to its `WellFounded.Nat.fix` (natFixG) instead of its
        -- equation lemma, whose right side calls `f._unary` again
        first | (delta $fn:ident; ev_head WellFounded.Nat.fix) | (delta $fn:ident; ev_head_unary) | unfold $fn:ident
        ($tac)
        done)
    let before := (← get).messages.toList.length
    let t0 ← IO.monoMsNow
    if slowMs?.isSome then IO.eprintln s!"[prop_gen] start {n}"
    -- no info trees: they would accumulate over the whole batch (GiBs of working set) and are only
    -- used for editor hovers
    withEnableInfoTree false (elabCommand stx)
    if let some ms := slowMs? then
      let dt := (← IO.monoMsNow) - t0
      if dt ≥ ms then IO.eprintln s!"[prop_gen] {n} {dt} ms"
    let msgs := (← get).messages.toList.drop before
    let badAxioms ← if (← getEnv).contains lem then
        liftCoreM do
          let ax ← Lean.collectAxioms lem
          return ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x))
      else pure true
    if msgs.any (·.severity == .error) || badAxioms then
      failed := failed.push n
    else
      ok := ok + 1
  if failed.isEmpty then
    logInfo m!"{label}: proved {ok}; failed 0"
  else
    logError m!"{label}: proved {ok}; failed {failed.size}: {failed.toList.take 40}"

elab "#maint_decode_slice " lo:num hi:num holds:ident prefixName:ident " by " tac:tacticSeq : command => do
  let kept ← maintDecoderCone
  propGenNamesBudgeted m!"maintenance-free A64 decode cone [{lo.getNat}:{hi.getNat}] of {kept.size}"
    (kept.extract lo.getNat hi.getNat) holds prefixName tac

macro "maintenance_decode_steps" : tactic =>
  `(tactic| repeat' first
    | assumption
    | (ev_head run Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | (ev_head ArmFull.writeReg; exact mt_writeReg _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact mt_writeReg _ _)
    | ev_unfold_head
    | exact mt_writeReg _ _
    | events_prims closure
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

end IsaWitness.Std.Leak
end
