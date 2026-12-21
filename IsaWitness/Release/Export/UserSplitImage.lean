/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Release.Export.UserSplitImageDefs
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem initial_get (x : Nat) : initial.mem.get? x = peekByte x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m).get? x =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) from
    (this cells ∅).trans (by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
                             rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem initial_mem : memOf initial = fun a => (peekByte a).getD 0 := by
  funext a
  rw [← initial_get]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

theorem scope (va : BitVec 64) (valid : (cfgAt initial va).isSome) (reads : safe va)
    (on : runVal (AArch64_S1Enabled (cfg va).regime simd.acctype) initial = some true) :
    InScope initial va simd (cfg va) where
  cfg := by unfold cfg; cases e : cfgAt initial va <;> simp_all
  el0 := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.el0
  nonsecure := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.nonsecure
  kind := .inr (.inr rfl)
  plain := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.plain
  s1on := on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by decide +kernel
  curSS := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.curSS
  noSPE := rfl
  debugQuiet := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [initial_mem] at ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp reads a ha) i (List.mem_range.mpr hi)
    rw [initial_get]
    simpa [isMMIO, Bool.or_eq_true] using h

theorem mem : MemPremises initial := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
end Base
end IsaWitness.Release.Instruction.Lanes.Split
