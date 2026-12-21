/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedWriteTrace
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.Export.UserStoreSteps
public import IsaWitness.ModelIface.Step.Export.UserCasCut
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring

public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.ByteLog
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Step.Export.UserStoreSteps
namespace IsaWitness.Release.Export.UserMapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

private def isEL20 : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem el20 {r : Option Regime} (h : isEL20 r = true) : r = some .Regime_EL20 := by
  cases r with
  | none => cases h
  | some r => cases r <;> first | rfl | cases h

theorem steps : MappedWriteSteps := by
  have scope : TScope start := by
    refine ⟨⟨?_, ?_⟩, el20 ?_, ?_, ?_⟩ <;> decide +kernel
  have ok : ∀ alt ∈ result.alts, ∃ a g p, alt.outcome = .ok 0x20000 a g p ∧
      (∀ i < 8, isMMIO (0x20000 + i) = false) ∧ 0x20000 + 8 ≤ 2 ^ 56 := by
    intro alt ha
    obtain ⟨a, g, p, e⟩ := (IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_ok ha).1
    refine ⟨a, g, p, e, ?_, by decide⟩
    intro i hi
    have z : (0x20000 + i) >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    unfold isMMIO
    rw [z]
    decide
  obtain ⟨_, t, run, u, ad, ret, pref, walk, va, pa, write⟩ :=
    alignedCut (n := 8) false false 0 IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope (.inl rfl) (by decide +kernel)
      IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.memory (by decide) (by decide) (by unfold inQuantity16; decide) (by simp) IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.little
      scope 0x20000 ok rfl
  intro t' h
  change (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t at run
  cases h.symm.trans run
  exact ⟨u, ad, ret, pref, walk, va, BitVec.eq_of_toNat_eq pa, write⟩

theorem bytes : MappedWriteBytes := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedWriteTrace.mapped_write_bytes steps

open IsaWitness.Std.Leak
theorem IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.store_done_cut_sat_actual :
    ∃ (s t : State) (acc : AccessDescriptor),
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      MemDoneCut s t [(true, 0#64, 8)] (byteWrites 0#64 (0#64) 8) :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.store_done_cut_sat bytes

/-- The actual mapped GB10 store has the same complete cut under the SVE-aware projection. -/
theorem IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.store_done_cut_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor),
      (Mem.Call.writePO 0#64 8 acc false false 0).run s = .ok () t ∧
      MemFaultCutV3 s t [(true, 0#64, 8)] (accBytes [(true, 0#64, 8)]).length
        (byteWrites 0#64 (0#64) 8) := by
  obtain ⟨t, run, cut⟩ := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.mapped_store_done bytes
  refine ⟨start,t,storeAcc,run,cut,?_⟩
  rw [List.take_length]
  exact (IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedWriteTrace.mapped_write_both steps t run).2

end IsaWitness.Release.Export.UserMapped
