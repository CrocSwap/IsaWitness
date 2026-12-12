/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ErrorCensus
public import IsaWitness.Std.Cycle.Proof.PacCallProjection
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Proof.FormErrorProjection
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D381/A40 PacErrorCalls: PAC calls are safe error calls

`pacErrorCalls`: under the gap context, with a pairwise-disjoint footprint holding `RC`, every PAC call (strip, add,
auth, addGeneric) satisfies `ErrorCalls W [.pac] r @term`, for every `term`. This is `pac_call_runOK2P` with
`ProjEnd r = TakenRegs r`; the terminal branch drops the state invariant. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- `RunOK2` with the state invariant dropped. -/
theorem runOK2_drop_inv {α : Type} {Is Iw E : State → Prop} {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : RunOK2 (fun _ => True) Iw E r := by
  cases r with
  | ok v t => trivial
  | error err t => cases err <;> exact h

/-- **PacErrorCalls.** -/
theorem pacErrorCalls {W : Footprint} {r : State} (hC : GapCtx W r) (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.pac] r @term := by
  intro α a u hk hi _
  cases a with
  | pac op =>
    have key : RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.pac op).run u) :=
      pac_call_runOK2P hC hWd hRC hi op
    exact ⟨fun _ => key, fun _ => runOK2_drop_inv key⟩
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
