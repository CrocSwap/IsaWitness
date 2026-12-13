/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
    IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem exclusiveAlignmentDecision {va : BitVec 64} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (!IsAligned__1 va n && !inQuantity16Flag va n) = !inQuantity16Flag va n := by
  cases flag : inQuantity16Flag va n
  · have outside : ¬ inQuantity16 va n := by
      intro inside
      have yes := (inQuantity16Flag_iff va n).2 inside
      rw [flag] at yes
      cases yes
    simp only [(orderedCross_width width outside).2, Bool.not_false, Bool.true_and]
  · simp only [Bool.not_true, Bool.and_false]

public theorem exclusiveMemRead_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = true) (noRcw : acc.rcw = false) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (backed : inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
                                           va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          ∧
        ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value t, Mem_read va n acc s = .ok value t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
  have guard t (frame : Frame s t) := exclusiveAtomicAlignment_run (va := va) (n := n)
    scope.execEL0 scope.noA32 scope.aa64el0 memory gpr noRcw scope.plain.2.2.2.1
    (by rw [exclusive]; rfl) (by omega) frame
  by_cases quantity : inQuantity16 va n
  · have good t (frame : Frame s t) := by
      simpa only [exclusiveAlignmentDecision width, (inQuantity16Flag_iff va n).2 quantity,
                  Bool.not_true, Bool.and_false] using guard t frame
    have raw := atomicRead_quantity scope gpr memory width quantity (by rw [exclusive]; rfl) little
        good (backed quantity) entry
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    rcases raw with ⟨v, t, read, regs⟩ | ⟨t, fault⟩
    · exact .inl ⟨v, t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq], regs⟩
    · exact .inr ⟨t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, fault]⟩
  · have flag : inQuantity16Flag va n = false := Bool.eq_false_iff.mpr fun yes =>
      quantity ((inQuantity16Flag_iff va n).1 yes)
    apply Or.inr
    exact memRead_alignmentFault_taken width
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false,
                                     exclusiveAlignmentDecision width,
        flag, (orderedCross_width width quantity).2, Bool.not_false, Bool.true_and]
            using guard t frame) scope.plain.2.2.2.1 entry

public theorem exclusiveMemStore_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = true) (noRcw : acc.rcw = false) (memory : MemPremises s)
    (value : BitVec (n * 8)) (little : runVal (BigEndian acc.acctype) s = some false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (backed : inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
                                           va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ t, Mem_set va n acc value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t := by
  have guard t (frame : Frame s t) := exclusiveAtomicAlignment_run (va := va) (n := n)
    scope.execEL0 scope.noA32 scope.aa64el0 memory gpr noRcw scope.plain.2.2.2.1
    (by rw [exclusive]; rfl) (by omega) frame
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  by_cases quantity : inQuantity16 va n
  · have good t (frame : Frame s t) := by
      simpa only [exclusiveAlignmentDecision width, (inQuantity16Flag_iff va n).2 quantity,
                  Bool.not_true, Bool.and_false] using guard t frame
    have raw := atomicStore_quantity scope gpr memory value width quantity (by rw [exclusive]; rfl)
        little good (backed quantity) entry
    rcases raw with ⟨out, t, written, regs⟩ | fault
    · cases out
      exact .inl ⟨t, written, regs⟩
    · exact .inr fault
  · have flag : inQuantity16Flag va n = false := Bool.eq_false_iff.mpr fun yes =>
      quantity ((inQuantity16Flag_iff va n).1 yes)
    exact .inr (memSet2_alignmentFault_taken false false value
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false,
                                     exclusiveAlignmentDecision width,
        flag, (orderedCross_width width quantity).2, Bool.not_false, Bool.true_and]
            using guard t frame) scope.plain.2.2.2.1 entry)

end IsaWitness.Std.Translate.Proof
