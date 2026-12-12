/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3FailDsbGap
import all IsaWitness.Std.Cycle.Proof.S3FailDsbGap
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D381/A40 DsbErrorCalls: the explicit `failDsbTransaction` call at `ExecInvP`

`dsbErrorCalls`: under the gap context, `ErrorCalls W [.failDsbTransaction] r @term` for every `term`. The call's
argument scope (`ErrorCallQ.scope`) is `DsbBody.inTransaction u.regs = true`. Gap 14's argument refutes it: `NoTx`
at the reached execute state, carried to `u` by `ExecInvW` since `FeatureImpl` and `TSTATE` are outside `W`. So there
is no `failDsbTransaction` outcome to project. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.Forms.System IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Under the gap context no `ExecInvW` state is inside a transaction. -/
theorem inTransaction_false_of_gap {W : Footprint} {sX u : State} (hC : GapCtx W sX) (hI : ExecInvW W sX u) :
    DsbBody.inTransaction u.regs = false := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩ := hC.reach
  have hTx := (noTx_of_reachExec inv s c acc0 H.toS3HypBase sF sX drawn w hReach).1
  have hF : Loc.field .FeatureImpl ∉ W :=
    gapCtx_not_mem hC _ (by decide) (by decide) (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])
  have hT : Loc.field .TSTATE ∉ W :=
    gapCtx_not_mem hC _ (by decide) (by decide) (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])
  exact inTransaction_false (noTx_of_execInvW hF hT hTx hI)

/-- **DsbErrorCalls.** -/
theorem dsbErrorCalls {W : Footprint} {r : State} (hC : GapCtx W r) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.failDsbTransaction] r @term := by
  intro α a u hk hi hq
  cases a with
  | failDsbTransaction =>
    have hQ : DsbBody.inTransaction u.regs = true := hq.scope
    rw [inTransaction_false_of_gap hC hi.1] at hQ
    exact absurd hQ (by decide)
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
