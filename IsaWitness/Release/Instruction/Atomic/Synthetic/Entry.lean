/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Release.Instruction.Atomic.Synthetic.RamDefs
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
import IsaWitness.Release.Export.SveV1.Step

@[expose] public noncomputable section
open IsaWitness.Std.Regime
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

open IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.Export.UserDebugRegisters



theorem mair : MairEncodingsWellFormed st.regs := by
  have h : ∀ i : Fin 8, MairByteOk st.regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R st.regs then
        Register.MAIR_EL2.get st.regs else Register.MAIR_EL1.get st.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

/-- The state runs EL0 in the host regime with a reserved code in the raw MAIR_EL1. So every theorem
about `st` also shows that the readiness conditions put nothing on MAIR_EL1 in that regime. -/
theorem reservedGuestMair : IsaWitness.Std.Leak.WalkRegime.host0R st.regs = true ∧
    ¬ MairByteOk st.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get st.regs) 0) := by
  unfold MairByteOk
  decide +kernel

theorem software : KernelMaintainedCfg st.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds st.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem user : Debug.UserCtx st := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold SecurityEncodingValid; decide +kernel

theorem secure : NonSecureCycle st.regs := by
  unfold NonSecureCycle
  decide +kernel

theorem off : Debug.Off st := by
  haveI := SveV1.stepSupplier
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    speOff_of_regs user secure software, rfl,
    brbeOff_of_regs user secure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel


theorem taken : TakenInv st st :=
  ⟨rfl, fun _ h => (h rfl).elim,
    fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩

theorem entry : ExecW st st := by
  refine ⟨⟨⟨off, user, ⟨?_, ?_⟩, ?_⟩, secure⟩, ⟨?_, rfl⟩, software, ?_, fun _ => rfl, taken⟩
  · decide +kernel
  · decide +kernel
  · change BranchType.BranchType_DIR ≠ BranchType.BranchType_RESET
    intro h
    cases h
  · unfold CycleSynchronousEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength
    decide +kernel
  · rfl

end IsaWitness.Release.Instruction.Atomic.Synthetic
