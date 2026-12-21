/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
public import IsaWitness.Release.TwoRun.SturAbortReady
import IsaWitness.Release.Export.UserWriteFaultExample
public import IsaWitness.Release.Export.UserReadAlignProjection
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.DebugOffRegs
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.Stur
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

namespace Single


open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.S3DcVa
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier


open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Instruction.Syndrome

private theorem abortWrite (s : State) (acc : AccessDescriptor)
    (scope : InScope s 4096 acc config) (store : StoreAcc acc)
    (M : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (faults : ∀ alt ∈ (translate config (memOf s) (accessOf acc true) 4096).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (rd : CycleExecReady s ∧ ExecFrame s.regs) (w : BitVec (8 * 8)) :
    ∃ t, (Mem.Call.write 4096 8 acc w).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  have ad := abort_ready_terminal rd.1 rd.2 (acc := acc)
    (by rcases store.gpr with e|e <;> rw [e] <;> rfl) s rfl
  have tf := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.translateData_fault_taken_with_terminal (n := 8) scope store.gpr true faults ad
  obtain ⟨t,h,k⟩ := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal.memSet2_data_quantity_fault_taken_with_terminal
    (n := 8) scope store M (by rcases store.gpr with e|e <;> rw [e] <;> rfl)
    w false (.inr (.inr (.inr (.inl rfl)))) (by unfold inQuantity16; decide +kernel) little tf
  exact ⟨t, by simpa only [Mem.Call.run, Mem_set, Sail.BitVec.castWidth_eq] using h,k⟩

theorem abort (D : AccessDescriptor) :
    ∃ t, sturCall ex 4096 (acc0 4096 D) (source 4096) (initial 4096) =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs (initial 4096) := by
  have M : MemPremises (initial 4096) :=
    ⟨premises.lse2,premises.noMTE2, by decide +kernel⟩
  have L : runVal (BigEndian AccessType.AccessType_GPR) (initial 4096) = some false :=
    by decide +kernel
  have A : StoreAcc (acc0 4096 D) := ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold sturCall
  refine abortWrite _ _ (scope0 4096 D rfl rfl (.inr rfl)) A M L ?_ abortReady _
  rw [em]
  exact IsaWitness.Release.Export.UserFaultExamples.nextFault.2

end Single
end
end IsaWitness.Release.TwoRun.Store
