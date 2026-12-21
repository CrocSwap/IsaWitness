/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
public import IsaWitness.Release.Export.UserSveFar
public import IsaWitness.Release.Instruction.Atomic.Synthetic.RamDefs
import IsaWitness.Release.Export.UserWriteFaultExample
import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface
open IsaWitness.Release.Instruction.Atomic.Synthetic (st entry chipMatch)
open IsaWitness.Release.Export.UserFaultExamples (nextPage nextFault)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
namespace IsaWitness.Release.Export.FarOccupancy
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
  (cycleEndRouting_iff cycleEpilogueReady_iff userEnd_ok_of_ready)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The model walks the unmapped second page, takes a data abort with the resulting
fault record, and completes the epilogue from the very same exception state. -/
private theorem traceFar (model : ModelFacts.ForArch) :
    ∃ (fault : FaultRecord) (s z final : State),
      s.regs = st.regs ∧ TranslationFaultShape fault ∧
      (fault.access.acctype == .AccessType_IFETCH) = false ∧
      AArch64_Abort 4096#64 fault s = .error (.User (.Error_ExceptionTaken ())) z ∧
      Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () final := by
  letI : Step.StepFacts := SveV1.stepSupplier
  letI : ModelFacts.ForArch := model
  obtain ⟨ad,s,_,alt,mem,_,agree,walk,_,abi⟩ :=
    Arch.ArchFacts.Exception.Internal.TranslateFault.Facts.translateAddress_with_fault_shape
      (hMF := model) nextPage true 16
  obtain ⟨kind,level,outcome⟩ := nextFault.2 alt mem
  rw [outcome] at agree
  simp only [Agrees] at agree
  have bad : IsFault ad = true := by
    rw [IsFault, agree.2.1]
    cases kind <;> rfl
  obtain ⟨shape,access⟩ := abi bad
  have data : (ad.fault.access.acctype == .AccessType_IFETCH) = false := by rw [access]; rfl
  have regs : s.regs = st.regs := by
    refine walk.1.trans ?_
    unfold leafBase
    split
    · rw [Arch.ArchFacts.Translate.Internal.L2.Igp.Facts.regsAt_data
        (hMF := model) (acc := storeAcc) rfl]
    · rfl
  have frame := entry.2.1
  have not16 : st.regs.__ThisInstrEnc ≠ .__T16 := by rw [frame.2]; intro h; cases h
  obtain ⟨_,_,_,z,_,_,_,_,_,_,_,_,taken,_,_,_,_,idle,ss⟩ :=
    Step.S3DataAbort.Facts.dataAbort_take st s 4096#64 ad.fault entry.1 frame.1.1
      frame.1.2.1 frame.1.2.2 not16 regs shape data
  obtain ⟨final,done⟩ := userEnd_ok_of_ready
    ((cycleEpilogueReady_iff z).2 ⟨idle,fun h => (cycleEndRouting_iff z).2 (ss h)⟩)
  exact ⟨ad.fault,s,z,final,regs,shape,data,taken,idle,done⟩

theorem abortInput :
    Exists fun [ModelFacts.ForArch] =>
      ModelFacts.Add.PairReads.Facts ∧ Step.StepFacts ∧
      Arch.ArchFacts.Fetch.FetchCongr.Open ∧ Step.S3DataAbort.Facts ∧
      Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts ∧
      ∃ (va : BitVec 64) (fault : FaultRecord) (u s z : State),
        CycleExecReady u ∧ MatchesChipFull gb10 u.regs ∧ s.regs = u.regs ∧
        TranslationFaultShape fault ∧ (fault.access.acctype == .AccessType_IFETCH) = false ∧
        AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z := by
  obtain ⟨fault,s,z,_,regs,shape,data,taken,_⟩ := traceFar inferInstance
  letI : Step.StepFacts := SveV1.stepSupplier
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    4096#64,fault,st,s,z,entry.1,chipMatch,regs,shape,data,taken⟩

theorem abortEndInput :
    Exists fun [ModelFacts.ForArch] =>
      ModelFacts.Add.PairReads.Facts ∧ Step.StepFacts ∧
      Arch.ArchFacts.Fetch.FetchCongr.Open ∧ Step.S3DataAbort.Facts ∧
      Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts ∧
      ∃ (va : BitVec 64) (fault : FaultRecord) (u s z final : State),
        CycleExecReady u ∧ MatchesChipFull gb10 u.regs ∧ s.regs = u.regs ∧
        TranslationFaultShape fault ∧ (fault.access.acctype == .AccessType_IFETCH) = false ∧
        AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z ∧
        Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () final := by
  obtain ⟨fault,s,z,final,regs,shape,data,taken,idle,done⟩ := traceFar inferInstance
  letI : Step.StepFacts := SveV1.stepSupplier
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    4096#64,fault,st,s,z,final,entry.1,chipMatch,regs,shape,data,taken,idle,done⟩


/-- A real data-abort receipt on the synthetic second-page walk and its successful epilogue. -/
theorem dataAbortReceipt :
    ∃ (s z t : State) (el : BitVec 2) (rec : ExceptionRecord),
      s.regs = st.regs ∧ (el = 1#2 ∨ el = 2#2) ∧ rec.exceptype = .Exception_DataAbort ∧
      z.regs.PSTATE.EL = el ∧ Iesb.Receipt Iesb.entrySub el rec st.regs._PC 0 s z ∧
      Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () t := by
  letI : Step.StepFacts := SveV1.stepSupplier
  obtain ⟨fault,before,z,t,regs,shape,data,taken,idle,done⟩ := traceFar inferInstance
  have frame := entry.2.1
  have not16 : st.regs.__ThisInstrEnc ≠ .__T16 := by rw [frame.2]; intro h; cases h
  obtain ⟨el,rec,s,u,level,kind,same,_,_,_,_,_,run,atEL,receipt,_⟩ :=
    Step.S3DataAbort.Facts.dataAbort_take st before 4096#64 fault entry.1 frame.1.1
      frame.1.2.1 frame.1.2.2 not16 regs shape data
  have eq : u = z := (EStateM.Result.error.inj (run.symm.trans taken)).2
  subst u
  rw [regs] at receipt
  exact ⟨s,z,t,el,rec,same,level,kind,atEL,receipt,idle,done⟩

end IsaWitness.Release.Export.FarOccupancy
