/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.AtomicProjection
import all IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
import all IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem atomicErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (ctx : GapCtx W r) (hw : WriteFpOK W) : ErrorCalls W [.atomic] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | atomic va cmp op acc =>
      obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
      obtain ⟨_, back, a64, _⟩ := reachExec_execInv H reach
      obtain ⟨n, rfl, c, sc, atc, mem, so, le, sz, ch, tags⟩ :=
        memAtomicArgs_of_gapCtx va cmp op acc H reach H.noMteStoreOnly back hi.1 hq.scope
      have h := atomic_projection hw a64 back hi cmp op sc atc mem so le sz ch tags
      exact ⟨fun _ => h, fun _ => runOK2_is_mono (fun _ _ => trivial) h⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem atomicErrorCalls_of_census {f : Form} {w : FormWitness f} {r : State}
    (term : ∀ {α : Type}, Call α → Prop) (fp : CensusFpOK w) (ctx : GapCtx (censusWritesFp w) r) :
    ErrorCalls (censusWritesFp w) [.atomic] r @term :=
  atomicErrorCalls @term ctx fp.2.2

end
end IsaWitness.Std.Cycle.Proof
