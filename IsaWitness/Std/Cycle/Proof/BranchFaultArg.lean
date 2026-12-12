/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The branch-target helper has no explicit return argument. Its continuation
is unreachable, so even a guard specific to the original state suffices. -/
theorem branchFaultArg {p : Prog} {G : Regs → Prop} (h : p.CallArgs @FaultArg G) :
    (EodCases.bteCall p).CallArgs @FaultArg G := by
  refine .call (fun _ _ => trivial) fun _ => Prog.CallArgs.mono ?_ h
  rintro _ ⟨s, t, _, hrun, _⟩
  exact (S3CallArgsAuto.dead_bte hrun).elim

theorem eodFaultArg (bti : Bool) {p : Prog} {G : Regs → Prop} (h : p.CallArgs @FaultArg G) :
    (EodCases.eodW bti p).CallArgs @FaultArg G := by
  cases bti
  · exact h
  · exact .test (branchFaultArg (Prog.CallArgs.mono (fun _ hr => hr.1) h))
      (Prog.CallArgs.mono (fun _ hr => hr.1) h)

/-- A branch program whose call list omits direct exception entry satisfies
the argument condition for every starting guard. -/
theorem faultArg_of_calls {p : Prog} {ks : List CallKind} (no : CallKind.takeException ∉ ks)
    (hc : p.Calls ks) (G : Regs → Prop) : p.CallArgs @FaultArg G := by
  induction hc generalizing G with
  | done => exact .done
  | raise => exact .raise
  | setRegs _ ih => exact .setRegs (ih _)
  | bump _ ih => exact .bump (ih _)
  | skip _ ih => exact .skip (ih _)
  | choose _ ih => exact .choose fun v => ih v _
  | peek _ ih => exact .peek fun v => ih v _
  | test _ _ it ie => exact .test (it _) (ie _)
  | call hm _ ih =>
    refine .call (fun s _ => ?_) fun v => ih v _
    suffices ∀ {α : Type} (a : Call α), a.kind ∈ ks → FaultArg s a from this _ (hm s)
    intro α a ha
    cases a with
    | exc e =>
      cases e with
      | takeException _ _ _ _ => exact (no ha).elim
      | _ => trivial
    | _ => trivial

end
end IsaWitness.Std.Cycle.Proof
