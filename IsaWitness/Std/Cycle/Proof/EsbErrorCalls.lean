/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.UserSysErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3EsbMain
public import IsaWitness.Std.Cycle.Proof.S3EsbLink
public import IsaWitness.Std.Cycle.Proof.S3EsbScope
import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME

/-!
# Error call of the `ESB` hint from the word scope (burn-5, pipeline A40 ESB)

The `ESB` form's word scope gives, at the decode state `r`, the three facts `EsbCallFacts r.regs`, a footprint
avoiding the registers they read (`EsbAvoid W`), and the S3 interrupt configuration (`FEAT_NMI` off, `FEAT_RAS` on).
They reach every call state (`esbCallFacts_execInvW_of`, `execInvW_featureAt_eq`), where the hint returns normally
(`esb_hint_run`). `userSysErrorCalls_esb` is `userSysErrorCalls` with its `esb` leaf discharged from these facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `ESB` meets the terminal error obligation under the word-scoped facts at the decode state. -/
theorem hintEsb_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (hF : EsbCallFacts r.regs) (hA : EsbAvoid W)
    (hNmi : featureAt r.regs .FEAT_NMI = false) (hRas : featureAt r.regs .FEAT_RAS = true) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  have hI := hi.1
  obtain ⟨hWA, hWF, hWS, hWH, hWE⟩ := hA
  have hU : EsbCallFacts u.regs := esbCallFacts_execInvW_of hWA hWF hWS hWH hWE hI hF
  unfold EsbCallFacts at hU
  obtain ⟨hPA, hV, hInt⟩ := hU
  have hCfg : CycleInterruptEntryConfig u.regs :=
    ⟨hI.1.1.2.1.1.1, (execInvW_featureAt_eq hI _).trans hNmi, hI.1.1.2.1.1.2.1,
      (execInvW_featureAt_eq hI _).trans hRas⟩
  obtain ⟨t, h, -, -, -⟩ := esb_hint_run hI hCfg hPA hV hInt
  exact runOK2_true_of_ok ⟨(), t, h⟩

/-- `userSysErrorCalls` with the `ESB` leaf from the word scope; `DC ZVA` stays the Gap 11 leaf. -/
theorem userSysErrorCalls_esb (W : Footprint) (r : State)
    (hF : EsbCallFacts r.regs) (hA : EsbAvoid W)
    (hNmi : featureAt r.regs .FEAT_NMI = false) (hRas : featureAt r.regs .FEAT_RAS = true)
    (zva : ∀ (t : BitVec 5) u, ExecInvP W r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.dcZva t)).run u)) :
    ErrorCalls W [.userSys] r @PartTakenTerm :=
  userSysErrorCalls W r (fun _ hi _ => hintEsb_errorOK hi hF hA hNmi hRas) zva

end
end IsaWitness.Std.Cycle.Proof
