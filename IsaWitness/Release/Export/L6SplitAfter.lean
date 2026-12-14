/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SplitFrame

public import IsaWitness.Release.Export.L6SplitLeaves
public import IsaWitness.ModelIface.Step.Export.L6EightRead

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.L5A.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
open IsaWitness.Release.L6.L5C

def cleared : State := { initial with regs := start.regs }
def cHigh : Cfg := (cfgAt cleared 0x1000#64).get (by decide +kernel)

theorem cleared_scope : InScope cleared 0x1000#64 simd cHigh where
  cfg := (Option.some_get _).symm
  el0 := second.el0
  nonsecure := second.nonsecure
  kind := second.kind
  plain := second.plain
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by decide +kernel
  curSS := IsaWitness.ModelIface.Step.Leak.L3A.Mapped.store_scope.curSS
  noSPE := rfl
  debugQuiet := IsaWitness.ModelIface.Step.Leak.L3A.Mapped.store_scope.debugQuiet
  descMem := by
    intro a ha i hi
    change a ∈ (translate cHigh (memOf initial) (accessOf simd true) 0x1000#64).reads at ha
    rw [initial_mem] at ha
    have reads : (translate cHigh (fun x => (peekByte x).getD 0) (accessOf simd true)
        0x1000#64).reads.all (fun a => (List.range 8).all fun i =>
          (peekByte (a + i)).isSome && !isMMIO (a + i)) = true := by decide +kernel
    have h := List.all_eq_true.mp (List.all_eq_true.mp reads a ha) i (List.mem_range.mpr hi)
    have eq : cleared.mem = initial.mem := rfl
    rw [eq,initial_get]
    simpa [isMMIO, Bool.or_eq_true] using h

end IsaWitness.Release.L6.L5A.Split
