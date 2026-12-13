/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- A memory call preserves all registers on return or supplies its actual abort state. -/
def MemoryTransferOutcome {α : Type} (action : SailM α) (s : State)
    (terminal : State → Prop) : Prop :=
  (∃ value final, action s = .ok value final ∧ final.regs = s.regs) ∨
    ∃ final, action s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final

theorem memoryTransfer_cycleOutcome {α : Type} {action : SailM α} {s : State}
    (phase : CycleExecReady s) (actual : MemoryTransferOutcome action s CycleEpilogueReady) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady
        (action s) :=
      by
  rcases actual with ⟨v, t, normal, regs⟩ | ⟨t, taken, terminal⟩
  · exact cycleDecodeOutcome_of_ok normal (cycleExecReady_sameRegs regs phase)
  · exact cycleDecodeOutcome_of_taken taken terminal

theorem PlainGprReadReady.transferOutcome {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} {terminal : State → Prop}
    (ready : PlainGprReadReady s va n acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    MemoryTransferOutcome (Mem_read va n acc) s terminal := by
  obtain ⟨scope, lanes, memory, little, wholeBacking, byteBacking, _⟩ := ready
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  by_cases quantity : inQuantity16 va n
  · exact memRead_quantity_data_normal_or_fault_regs_with_terminal scope noHalves width data
      unordered
      quantity memory little (wholeBacking quantity) (entry s rfl)
  · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width quantity
    have raw := memRead2_dataByteCross_normal_or_fault_regs_with_terminal scope (lanes quantity)
        noHalves data
      memory unordered nonByte false misaligned quantity
      (fun i hi aligned t regs stable alt member pa attrs ng gp result => by
        obtain ⟨ordinary, bound, bytes⟩ :=
          byteBacking quantity i hi aligned t regs stable alt member pa attrs ng gp result
        exact ⟨fun j hj => by simpa only [show j = 0 by omega, Nat.add_zero] using ordinary,
               bound, bytes⟩)
      (fun _ _ t regs _ => entry t regs)
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold MemoryTransferOutcome Mem_read
    rcases raw with ⟨v, t, returned, regs⟩ | ⟨t, failed, ready⟩
    · exact .inl ⟨v, t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, returned, Sail.BitVec.castWidth_eq], regs⟩
    · exact .inr ⟨t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, failed], ready⟩

theorem plainStore_transferOutcome {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} {terminal : State → Prop}
    (scope : InScope s va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (lanes : ¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (whole : inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
                                          va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (bytes : ¬ inQuantity16 va n → ∀ i < n, ∀ aligned t, t.regs = s.regs →
      CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    MemoryTransferOutcome (Mem_set va n acc value) s terminal := by
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  unfold MemoryTransferOutcome Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  have raw :
      (∃ final, Mem_set__2 va n acc false false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ()))
          final ∧ terminal final :=
        by
    by_cases quantity : inQuantity16 va n
    · exact memSet2_quantity_data_normal_or_fault_regs_with_terminal scope store memory noHalves
        value
        width quantity little (whole quantity) (entry s rfl)
    · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width quantity
      exact memSet2_dataByteCross_normal_or_fault_regs_with_terminal scope (lanes quantity) store
          memory noHalves
        value nonByte false misaligned quantity little (bytes quantity) entry
  rcases raw with ⟨t, written, regs⟩ | taken
  · exact .inl ⟨(), t, written, regs⟩
  · exact .inr taken

end IsaWitness.Std.UserView.Decode
end
