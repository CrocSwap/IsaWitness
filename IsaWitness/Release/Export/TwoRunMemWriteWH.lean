/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
public import IsaWitness.ModelIface.Step.Export.TwoRunMemWriteWH

/-! Successful 16-byte GPR pair stores to private bytes have equal erased events and
occurrence counters, including when the store crosses a 16-byte quantity boundary. -/
public section
namespace IsaWitness.Release.TwoRun.PrivateWrite
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
export IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH (Controls Related)
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

theorem ready {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64}
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (priv : ∀ plan, ArchExport.Mem.Store.writePlan s va 16 = some plan → ∀ p ∈ plan, ¬ pub p.1)
    (ws : WriteReady s va acc 16 true false) (wt : WriteReady t va acc 16 true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (aligned : isAligned va 8 = true) (v v' : BitVec (16 * 8)) :
    ∃ x y, (Mem.Call.writeP va 16 acc true v).run s = .ok () x ∧
      (Mem.Call.writeP va 16 acc true v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y :=
  readyOfLane (fun a pl cfg ok pos bound qty small =>
    PlanProof.writeLane a pl cfg ok pos bound qty small)
    r tables priv ws wt gpr plain aligned v v'

end IsaWitness.Release.TwoRun.PrivateWrite
end
