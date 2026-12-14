/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.ModelIface.Step.S3Zva
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private def zeroAcc : AccessDescriptor :=
  (runVal (CreateAccDescDCZero false true) start).get (by decide +kernel)

private theorem constructed : DcZeroDescS start.regs zeroAcc := by
  refine ⟨start, (match CreateAccDescDCZero false true start with
    | .ok _ s => s
    | .error _ s => s), rfl, rfl⟩

private theorem zeroScope : DcScope start 0#64 zeroAcc config where
  cfg := store_scope.cfg
  el0 := rfl
  nonsecure := rfl
  kind := ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
  plain := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  s1on := by decide +kernel
  execEL0 := store_scope.execEL0
  aarch64 := store_scope.aarch64
  aa64el0 := store_scope.aa64el0
  noA32 := store_scope.noA32
  curSS := by rw [store_scope.curSS, store_scope.nonsecure]; rfl
  noSPE := store_scope.noSPE
  debugQuiet := store_scope.debugQuiet
  descMem := by
    have eq : accessOf zeroAcc true = accessOf storeAcc true := rfl
    rw [eq]
    exact store_scope.descMem

private def target : Option (Nat × Option LeafUpdate) → Bool
  | some (pa, none) => pa == 0x20000
  | _ => false

private theorem of_target {r : Option (Nat × Option LeafUpdate)} (h : target r = true) :
    r = some (0x20000, none) := by
  unfold target at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

/-- A DC ZVA descriptor built by Sail on GB10 selects an actual writable mapped byte. -/
theorem zero_desc_sat :
    ∃ (s : State) (c : Cfg) (acc : AccessDescriptor),
      s = start ∧ DcZeroDescS s.regs acc ∧ DcScope s 0#64 acc c ∧
      acc.acctype = .AccessType_DCZero ∧ accessOf acc true = ⟨false, false, true, true⟩ ∧
      okResult (translate c (memOf s) (accessOf acc true) 0#64) = some (0x20000, none) ∧
      s.mem.get? 0x20000 = some 0 := by
  refine ⟨start, config, zeroAcc, rfl, constructed, zeroScope, rfl, rfl, ?_, ?_⟩
  · rw [start_mem, show accessOf zeroAcc true = accessOf storeAcc true from rfl]
    apply of_target
    decide +kernel
  · rw [start_get]
    decide +kernel

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
