/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.ModelIface.Step.Leak.Defs.LeakVocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic

/-! `AArch64_PCAlignmentFault` never returns `.ok` (LeakFacts `pcAlignmentFault_noOk`). The NoOk
chain is v10 `UserView/Decode/Handoff/Internal/TakeException.lean`, verbatim (that module is not
ported; the lemmas live here under `LeakInst` so a later port of it cannot clash, C13). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode (NoOk)
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.Leak.LeakInst
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem noOk_bind_right {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := by
  intro s v t h
  change EStateM.bind x k s = .ok v t at h
  cases ox : x s with
  | ok a u => rw [EStateM.bind, ox] at h; exact hk a u v t h
  | error e u => rw [EStateM.bind, ox] at h; cases h

theorem noOk_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → NoOk a) (hb : ¬ p → NoOk b) : NoOk (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h

theorem noOk_endOfInstruction : NoOk (EndOfInstruction ()) := by
  intro s v t h
  simp [EndOfInstruction, sailThrow, PreSail.sailThrow, EStateM.throw] at h

theorem takeExceptionInDebugState_noOk (el : BitVec 2) (rec : ExceptionRecord) :
    NoOk (AArch64_TakeExceptionInDebugState el rec) := by
  unfold AArch64_TakeExceptionInDebugState
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem takeException_noOk (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    ∀ s v t, AArch64_TakeException el rec ret off s ≠ .ok v t := by
  change NoOk (AArch64_TakeException el rec ret off)
  unfold AArch64_TakeException
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.AArch64_TakeExceptionInDebugState; exact
         takeExceptionInDebugState_noOk _ _)
    | (ev_head ArmFull.Functions.EndOfInstruction; exact noOk_endOfInstruction)
    | ev_casesOn
    | ev_cases)

theorem pcAlignmentFault_noOk : NoOk (AArch64_PCAlignmentFault ()) := by
  unfold AArch64_PCAlignmentFault
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
    | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.Functions.AArch64_TakeException; exact takeException_noOk _ _ _ _))

end IsaWitness.Std.Leak.LeakInst

end
