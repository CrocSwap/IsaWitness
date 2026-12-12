/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EsbErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3EsbScope
import all IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Base.Schema.Defs

/-!
# userSys error calls under the ESB run condition (burn-5, pipeline A40 ESB, census auxiliary)

`userSysErrorCallR`: the two `ErrorCalls` branches for one `userSys` call that also meets the run condition
`EsbRunR W r u a` (every call of every form's program does, `esbRunR_callArgs`). A hint-`ESB` call then carries the
word-scoped facts; every other call is as in `userSysErrorCalls`. For an auxiliary census proof whose final
`ErrorCalls` statement is unchanged. `DC ZVA` stays the Gap 11 leaf `zva`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem userSysErrorCallR {W : Footprint} {r : State}
    (hNmi : featureAt r.regs .FEAT_NMI = false) (hRas : featureAt r.regs .FEAT_RAS = true)
    (zva : ∀ (t : BitVec 5) u, ExecInvP W r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.dcZva t)).run u))
    {α : Type} (a : Call α) (u : State) (hk : a.kind ∈ [CallKind.userSys]) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u a) (hR : EsbRunR W r u a) :
    (¬ PartTakenTerm a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (PartTakenTerm a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) := by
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
      refine ⟨fun hn => absurd trivial hn, fun _ => hint_errorOK_esb h hi hq fun e => ?_⟩
      subst e
      rcases hR with hn | ⟨hF, hA⟩
      · exact (hn : False).elim
      · exact hintEsb_errorOK hi hF hA hNmi hRas
    | dcZva t =>
      exact ⟨fun _ => zva t u hi hq, fun h => absurd h (by simp [PartTakenTerm])⟩
    | timedWait tw => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
