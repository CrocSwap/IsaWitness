/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
public import IsaWitness.ModelIface.Step.Export.TwoRunMemWriteWH

/-! Successful 8- and 16-byte GPR pair stores to private bytes have equal erased events and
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
    (n := 8) (Or.inr rfl) r tables priv ws wt gpr plain aligned v v'

/-- A pair of 32-bit registers may cross a 16-byte quantity boundary at offset twelve. -/
theorem pair8_4 {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64}
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (priv : ∀ plan, ArchExport.Mem.Store.writePlan s va 8 = some plan → ∀ p ∈ plan, ¬ pub p.1)
    (ws : WriteReady s va acc 8 true false) (wt : WriteReady t va acc 8 true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (aligned : isAligned va 4 = true) (v v' : BitVec (8 * 8)) :
    ∃ x y, (Mem.Call.writeP va 8 acc true v).run s = .ok () x ∧
      (Mem.Call.writeP va 8 acc true v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y :=
  readyOfLane (fun a pl cfg ok pos bound qty small =>
    PlanProof.writeLane a pl cfg ok pos bound qty small)
    (n := 4) (Or.inl rfl) r tables priv ws wt gpr plain aligned v v'

/-- A pair of 32-bit registers at an eight-byte aligned address fits one quantity.
The two stores may carry different data. -/
theorem pair8 {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64}
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (ws : WriteReady s va acc 8 true false) (wt : WriteReady t va acc 8 true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (aligned : isAligned va 8 = true) (v v' : BitVec (8 * 8)) :
    ∃ x y, (Mem.Call.writeP va 8 acc true v).run s = .ok () x ∧
      (Mem.Call.writeP va 8 acc true v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  refine singleOfLane (fun a pl cfg ok pos bound qty small =>
    PlanProof.writeLane a pl cfg ok pos bound qty small)
    true r tables ws wt gpr plain (by decide) (inQuantity16_of_aligned (by decide) aligned) ?_ v v'
  simp [isAligned] at aligned ⊢
  omega

/-- Aligned scalar stores have the same erased trace for independently chosen data. -/
theorem scalar {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (ws : WriteReady s va acc n false false) (wt : WriteReady t va acc n false false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : isAligned va n = true) (v v' : BitVec (n * 8)) :
    ∃ x y, (Mem.Call.write va n acc v).run s = .ok () x ∧
      (Mem.Call.write va n acc v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y :=
  scalarOfLane (fun a pl cfg ok pos bound qty small =>
    PlanProof.writeLane a pl cfg ok pos bound qty small)
    r tables ws wt gpr plain size (inQuantity16_of_aligned size aligned) aligned v v'

end IsaWitness.Release.TwoRun.PrivateWrite
end
