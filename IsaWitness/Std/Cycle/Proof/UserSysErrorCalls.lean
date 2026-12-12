/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.WfxErrorCalls
public import IsaWitness.Std.Cycle.Proof.UserSysKeyedErr
public import IsaWitness.Std.Cycle.Proof.PStateErrorCalls
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Base.Schema.Defs

/-!
# ErrorCalls of the EL0 system calls (burn-5, pipeline A40 system ErrorCalls)

`userSysErrorCalls`: every call of kind `userSys` under `PartTakenTerm`. The terminal calls (register read / write,
keyed access, PSTATE immediate, hints) are proved; two leaves stay hypotheses:
* `esb`: the `ESB` hint (its facts `EsbCallFacts` are word-scoped, not in `ErrorCallQ`);
* `zva`: `DC ZVA`, the one non-terminal call, whose body is Gap 11's DC ZVA leaf (shared with `Call.sys`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem userSysErrorCalls (W : Footprint) (r : State)
    (esb : ∀ u, ExecInvP W r u → ErrorCallQ u (.userSys (.hint .SystemHintOp_ESB)) →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.userSys (.hint .SystemHintOp_ESB)).run u))
    (zva : ∀ (t : BitVec 5) u, ExecInvP W r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.dcZva t)).run u)) :
    ErrorCalls W [.userSys] r @PartTakenTerm := by
  intro α a u hk hi hq
  cases a with
  | userSys op =>
    cases op with
    | read reg t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysRead_errorOK reg t hi⟩
    | write reg t =>
      have hw : reg.writable = true := hq.scope
      exact ⟨fun h => absurd trivial h, fun _ => userSysWrite_errorOK_of_writable reg t hw hi⟩
    | keyed row t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysKeyed_errorOK row t hi⟩
    | msrImm op1 crm op2 field operand =>
      exact ⟨fun h => absurd trivial h, fun _ => msrImm_errorOK op1 crm op2 field operand hi hq⟩
    | hint h =>
      exact ⟨fun hn => absurd trivial hn,
        fun _ => hint_errorOK_esb h hi hq (fun e => by subst e; exact esb u hi hq)⟩
    | dcZva t =>
      exact ⟨fun _ => zva t u hi hq, fun h => absurd h (by simp [PartTakenTerm])⟩
    | timedWait tw => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
