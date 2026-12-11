/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Base.Features
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.MaintenanceDecode.Top
import all IsaWitness.Std.UserView.Leak.MaintenanceDecode.Plan
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events

public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.Events

set_option autoImplicit false
set_option maxRecDepth 12000

@[irreducible] def AppendsEvents {α : Type} (action : SailM α) : Prop :=
  ∀ s, EventsPrefix s (resultState (action s))

private theorem appends_of_maint {α : Type} {action : SailM α} (proof : MaintFreeRun action) :
    AppendsEvents action := by
  unfold AppendsEvents
  unfold MaintFreeRun at proof
  intro s
  obtain ⟨_, appended, _⟩ := proof s
  exact EventsPrefix.of_append appended

private theorem append_bind {α β : Type} (p : SailM α) (f : α → SailM β)
    (first : AppendsEvents p) (rest : ∀ x, AppendsEvents (f x)) : AppendsEvents (p >>= f) := by
  unfold AppendsEvents at *
  intro s
  have earlier := first s
  simp only [Bind.bind, EStateM.bind]
  cases h : p s with
  | error e t => rwa [h] at earlier
  | ok x t =>
    rw [h] at earlier
    exact earlier.trans (rest x t)

private theorem append_tryCatch {α : Type} (p : SailM α) (onError : Sail.Error exception → SailM α)
    (first : AppendsEvents p) (rest : ∀ e, AppendsEvents (onError e)) :
    AppendsEvents (EStateM.tryCatch p onError) := by
  unfold AppendsEvents at *
  intro s
  have earlier := first s
  simp only [EStateM.tryCatch]
  cases h : p s with
  | ok v t => rwa [h] at earlier
  | error e t =>
    rw [h] at earlier
    exact earlier.trans (rest e t)

private theorem append_log (e : Event) : AppendsEvents (PreSail.logEvent e : SailM Unit) := by
  unfold AppendsEvents
  intro s
  rw [PreSail.logEvent_apply]
  refine ⟨[e], ?_⟩
  change (s.events.push e).toList = s.events.toList ++ [e]
  simp

private theorem appendClosure : ClosedOnEvents @AppendsEvents (fun _ => True) where
  pure := fun x => appends_of_maint (mt_pure x)
  bind := append_bind
  throw := fun e => appends_of_maint (mt_throw e)
  readReg := fun r => appends_of_maint (mt_readReg r)
  logEvent := fun e _ => append_log e
  occLabel := fun n => appends_of_maint (mt_occ n)
  chooseAt := fun p l => appends_of_maint (mt_choice p l)
  choose := fun p => appends_of_maint (closure.choose p)
  memRead := fun r => appends_of_maint (mt_memRead r)
  memWrite := fun r => appends_of_maint (mt_memWrite r)
  writeByte := fun a b => appends_of_maint (mt_writeByte a b)
  tryCatch := append_tryCatch

private theorem append_cache (op : Arch.cache_op) : AppendsEvents (PreSail.sail_cache_op op : SailM Unit) :=
  append_log (.cacheOp op)

private theorem append_tlbi (op : Arch.tlb_op) : AppendsEvents (PreSail.sail_tlbi op : SailM Unit) :=
  append_log (.tlbi op)


private theorem append_tlbi_wrapper (op : Arch.tlb_op) :
    AppendsEvents (ArmFull.ConcurrencyInterfaceV1.sail_tlbi op : SailM Unit) := by
  exact append_tlbi op

private theorem append_cache_wrapper (op : Arch.cache_op) :
    AppendsEvents (ArmFull.ConcurrencyInterfaceV1.sail_cache_op op : SailM Unit) := by
  exact append_cache op

local macro "prove_event_prefix" : tactic =>
  `(tactic| repeat' first
    | assumption
    | ev_known IsaWitness.Std.Leak.AppendAuto
    | (apply appends_of_maint; ev_known IsaWitness.Std.Leak.MaintenanceAuto)
    | (ev_head run Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | apply append_cache_wrapper
    | apply append_tlbi_wrapper
    | (ev_head ArmFull.writeReg; exact appends_of_maint (mt_writeReg _ _))
    | events_heads appendClosure
    | events_prims appendClosure
    | exact True.intro
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

open Lean Elab Command in
private meta def appendDecoderTail : CommandElabM (Array Name) := do
  let env ← getEnv
  let proved ← maintDecoderCone
  let names := callOrder env `ArmFull.Functions.__DecodeA64
  names.filterM fun name => do
    if proved.contains name then return false
    unless (env.find? name).any (fun info => match info with | .defnInfo _ => true | _ => false) do
      return false
    isMonadicFn name

open Lean Elab Command in
run_cmd do
  let names ← appendDecoderTail
  -- Maintenance-free calls use the existing proofs.
  logInfo m!"A64 append proof adds {names.size} definitions"
  propGenNamesBudgeted "A64 append-only complement" names (mkIdent `AppendsEvents)
    (mkIdent `IsaWitness.Std.Leak.AppendAuto) (← `(tacticSeq| prove_event_prefix))

variable {real : Type} [SailReal real]

private theorem executeA64AppendsEvents (word : BitVec 32) :
    AppendsEvents (ExecuteA64 (real := real) word) := by
  unfold ExecuteA64
  prove_event_prefix

private theorem tryDecodeA64AppendsEvents (word : BitVec 32) :
    AppendsEvents (__TryDecodeExecute (real := real) .__A64 word) := executeA64AppendsEvents (real := real) word

private theorem decodeExecuteA64AppendsEvents (word : BitVec 32) :
    AppendsEvents (__DecodeExecute (real := real) .__A64 word) := by
  unfold __DecodeExecute
  apply append_tryCatch
  · exact tryDecodeA64AppendsEvents (real := real) word
  · intro error
    cases error with
    | User reason =>
      change AppendsEvents (if IsSEE reason then
        __TryDecodeExecute (real := real) .__A64 word else sailThrow reason)
      split
      · exact tryDecodeA64AppendsEvents (real := real) word
      · exact appends_of_maint (mt_throw _)
    | _ => exact appends_of_maint (mt_throw _)

/-- A64 decoding preserves all previously emitted Sail events, including
through a SEE retry and when execution stops with an error. -/
theorem decodeExecuteA64_eventsPrefix (word : BitVec 32) (before : State) :
    EventsPrefix before (resultState (__DecodeExecute (real := real) .__A64 word before)) := by
  have prefixProof := decodeExecuteA64AppendsEvents (real := real) word
  unfold AppendsEvents at prefixProof
  exact prefixProof before

end IsaWitness.Std.Leak
end
