/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

theorem pairAlign {va : BitVec 64} {n : Nat} (width : n = 8 ∨ n = 16) :
    IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = isAligned va (n / 2) := by
  simpa only [Bool.true_eq, ite_true] using
    (readAlignment (va := va) (n := n) (pair := true) (aligned := isAligned va (n / 2))
      (by omega) (fun _ => width) rfl)

/-- In one 16-byte quantity the actual paired load reads its backed payload or takes its translation
    fault. -/
theorem memRead2_pair_quantity_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntry s acc) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final) ∨
      ∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final
          :=
        by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by unfold accessOf; rw
      [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈
        (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _)
          pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap,
             fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨value, final, completed, _⟩ :=
      memRead2_quantity_run (pair := true) (hi := false) scope data memory
      size (fun _ => width) quantity (aligned := isAligned va (n / 2)) rfl noHalves little chunks
      (by rw [unordered]; intro impossible; cases impossible)
    exact Or.inl ⟨value, final, completed⟩
  · refine Or.inr (memRead2_quantity_fault_taken memory size gpr true ?_ quantity ?_)
    · intro t frame
      simpa only [ite_true, pairAlign width] using
        (readAlignGate scope data memory frame.1 (n := n) (va := va)
          (aligned := isAligned va (n / 2)) (by rw [unordered]; intro h; cases h))
    · simpa only [ite_true, pairAlign width] using
        (translateGpr_fault_taken (n := n) scope gpr (isAligned va (n / 2)) faults entry)

/-- In one 16-byte quantity the actual paired store writes to ordinary RAM or takes its translation
    fault. -/
theorem memSet2_pair_quantity_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntry s acc) :
    (∃ final, Mem_set__2 va n acc true false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by unfold accessOf; rw
      [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈
        (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨_, final, completed, _⟩ := memSet2_unalignedPairQ_run false value scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      exact Or.inl ⟨final, completed⟩
    · have natural : va.toNat % (n / 2) = 0 := by unfold isAligned at aligned; simpa using aligned
      obtain ⟨_, final, completed, _⟩ := memSet2_pairQ_run false value scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      exact Or.inl ⟨final, completed⟩
  · exact Or.inr
      (memSet2_quantity_fault_taken scope store memory gpr value true size quantity little
      (by simpa only [ite_true, pairAlign width] using
        (translateGpr_fault_taken (n := n) scope gpr (isAligned va (n / 2)) faults entry)))

end IsaWitness.Std.Translate.Proof

end
