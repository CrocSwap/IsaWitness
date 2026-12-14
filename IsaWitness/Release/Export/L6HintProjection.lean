/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6WaitProjection
import IsaWitness.Cycle.Export.S3
import IsaWitness.Cycle.Export.S3StageB
import IsaWitness.Release.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Faults

namespace IsaWitness.Release.Export.L6SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

theorem esb_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (hn : featureAt r.regs .FEAT_NMI = false)
    (hs : EsbRunR W r u (.userSys (.hint .SystemHintOp_ESB))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  obtain ⟨a, v, intdis⟩ :=
    IsaWitness.Export.S3StageB.esbFacts_of_runR hi.1 hs rfl
  have ready := hi.1.1.1.1
  have hfeat := (IsaWitness.Export.S3.execInvW_featureAt_eq hi.1 _).trans hn
  obtain ⟨t, run, _⟩ := IsaWitness.ModelIface.Arch.S3Esb.Facts.esb_hint_run
    ready.1.user ready.1.off ready.2.1 hfeat
    hi.1.1.1.2.1.1.2.1 a v intdis
  have eq : (Call.userSys (.hint .SystemHintOp_ESB)).run u = .ok () t := run
  rw [eq]
  trivial

/-- Hint outcomes under the ESB restriction at the decoded instruction. -/
theorem allHints_errorOK {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (hn : featureAt r.regs .FEAT_NMI = false)
    (h : SystemHintOp) (hq : ErrorCallQ u (.userSys (.hint h)))
    (hs : EsbRunR W r u (.userSys (.hint h))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.hint h)).run u) := by
  apply hint_errorOK h hi hq
  rintro (rfl | hw)
  · exact esb_errorOK hi hn hs
  · exact wait_errorOK hi h hw

end IsaWitness.Release.Export.L6SysErrorCalls
