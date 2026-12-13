/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PlainMemoryOutcome
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PlainMemoryOutcome
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Normal execution or an architectural exception, with readiness at its actual state. -/
def MemoryBodyOutcome {α : Type} (normal : State → Prop)
    (result : EStateM.Result (Sail.Error exception) State α) : Prop :=
  (∃ v t, result = .ok v t ∧ normal t) ∨
    ∃ t, result = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t

theorem MemoryBodyOutcome.checked {α : Type} {I : State → Prop}
    {action : SailM α} {s : State} (h : MemoryBodyOutcome I (action s)) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady I CycleEpilogueReady (action s)
        :=
      by
  rcases h with ⟨v, t, returned, ready⟩ | ⟨t, taken, ready⟩
  · exact cycleDecodeOutcome_of_ok returned ready
  · exact cycleDecodeOutcome_of_taken taken ready

/-- Keep the reached normal state when applying a program-specific predicate. -/
theorem MemoryBodyOutcome.strengthen {α : Type} {I Extra : State → Prop}
    {result : EStateM.Result (Sail.Error exception) State α} (h : MemoryBodyOutcome I result)
    (extra : ∀ v t, result = .ok v t → Extra t) :
    MemoryBodyOutcome (fun t => I t ∧ Extra t) result := by
  rcases h with ⟨v, t, returned, ready⟩ | taken
  · exact .inl ⟨v, t, returned, ready, extra v t returned⟩
  · exact .inr taken

/-- The stack check can return to the selected memory operation or take its architectural abort. -/
theorem baseProg_memoryOutcome {I : State → Prop} (rn : BitVec 5) (k : BitVec 64 → Prog) (s : State)
    (check : rn.toNat = 31 → spBad s.regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState s) = .error (.User (.Error_ExceptionTaken ()))
          t ∧
        CycleEpilogueReady t)
    (payload : ∀ va before, SimdMemoryAddress rn s va before → MemoryBodyOutcome I
     ((k va).run before)) :
    MemoryBodyOutcome I ((baseProg rn k).run s) := by
  unfold baseProg
  by_cases useSP : rn.toNat = 31
  · simp only [useSP, ite_true]
    have cut : skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s) =
        spCheckState s :=
      by
      rw [LdstKit.skipState_append]; rfl
    have regs : (spCheckState s).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs]
    simp only [spCheckProg, Prog.run_bump, Prog.run_skip, cut, Prog.run_test]
    cases bad : spBad s.regs
    · simpa only [regs, bad, Bool.false_eq_true, ite_false, Prog.run_peek] using
        payload _ _ (.inl ⟨useSP, bad, rfl, rfl⟩)
    · obtain ⟨t, taken, ready⟩ := check useSP bad
      simp only [regs, bad, ite_true, Prog.run_call, Call.run, Exc.run]
      exact .inr ⟨t, by simp only [taken], ready⟩
  · simpa only [ite_eq_right useSP, Prog.run_peek] using payload _ _ (.inr ⟨useSP, rfl, rfl⟩)

theorem loadNoWritebackProg_memoryOutcome (first second : Nat) (tag : Bool) (dsz regsize : Nat)
    (signed : Bool) (rn rt : BitVec 5) (offset : BitVec 64) (s : State)
    (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (loadBaseState first second s) va before →
      Register.SPESampleInFlight.get before.regs = false ∧
        MemoryTransferOutcome (Mem_read (va + offset) (dbytes dsz) (loadAccess first second tag s))
          before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
        ((loadProg first second dsz regsize signed rn rt offset false false false tag).run s) :=
      by
  simp only [loadProg, Prog.run_bump, accGPRProg_run, wbTail, Bool.false_eq_true, ite_false]
  refine baseProg_memoryOutcome rn _ (loadBaseState first second s) check ?_
  intro va before selected
  have beforeRegs := selected.regs.trans (loadBaseState_regs first second s)
  obtain ⟨noSPE, payload⟩ := memory va before selected
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  rcases payload with ⟨value, t, read, regs⟩ | ⟨t, failed, ready⟩
  · let result := loadVal dsz regsize signed (Sail.BitVec.castWidth value)
    have next := cycleExecReady_writeX64 t (cycleExecReady_sameRegs (regs.trans beforeRegs) phase)
        rt result
    have preservesSampling : Register.SPESampleInFlight.get (writeX64 rt result t.regs) =
        Register.SPESampleInFlight.get t.regs := by
      unfold writeX64
      split <;> rfl
    have sampling : Register.SPESampleInFlight.get (writeX64 rt result t.regs) = false :=
      preservesSampling.trans (regs ▸ noSPE)
    dsimp only [result] at sampling
    simp only [loadAccess, loadDescriptorState] at read
    simp only [read, setX, Prog.run_setRegs, speTail, Prog.run_test, sampling, Bool.false_eq_true,
               ite_false]
    exact .inl ⟨(), _, rfl, next⟩
  · simp only [loadAccess, loadDescriptorState] at failed
    exact .inr ⟨t, by simp only [failed], ready⟩

theorem storeNoWritebackProg_memoryOutcome (first second : Nat) (tag : Bool) (dsz : Nat)
    (rn rt : BitVec 5) (offset : BitVec 64) (s : State)
    (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (loadBaseState first second s) va before →
      Register.SPESampleInFlight.get before.regs = false ∧
        MemoryTransferOutcome (Mem_set (va + offset) (dbytes dsz) (storeAccess first second tag s)
          (Sail.BitVec.castWidth (storeData dsz rt before.regs))) before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
        ((storeProg first second dsz rn rt offset false false false false tag).run s) :=
      by
  simp only [storeProg, Prog.run_bump, accGPRProg_run, storeDataProg, wbTail, Bool.false_eq_true,
             ite_false]
  refine baseProg_memoryOutcome rn _ (loadBaseState first second s) check ?_
  intro va before selected
  have beforeRegs := selected.regs.trans (loadBaseState_regs first second s)
  obtain ⟨noSPE, payload⟩ := memory va before selected
  simp only [Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
  rcases payload with ⟨value, t, written, regs⟩ | ⟨t, failed, ready⟩
  · cases value
    have sampling : Register.SPESampleInFlight.get t.regs = false := regs ▸ noSPE
    simp only [storeAccess, loadDescriptorState] at written
    simp only [written, speTail, Prog.run_test, sampling, Bool.false_eq_true, ite_false]
    exact .inl ⟨(), _, rfl, cycleExecReady_sameRegs (regs.trans beforeRegs) phase⟩
  · simp only [storeAccess, loadDescriptorState] at failed
    exact .inr ⟨t, by simp only [failed], ready⟩

end IsaWitness.Std.UserView.Decode
end
