/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.ModelIface.Step.S3Zva
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private def zeroFields (a : AccessDescriptor) : Prop :=
  a.el = EL0 ∧ a.ss = .SS_NonSecure ∧ a.acctype = .AccessType_DCZero ∧
  a.read = false ∧ a.write = true ∧ a.transactional = false ∧ a.nonfault = false ∧
  a.firstfault = false ∧ a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false

private def checkedZero : Option AccessDescriptor → Bool
  | none => false
  | some a =>
    match a.ss, a.acctype with
    | .SS_NonSecure, .AccessType_DCZero =>
      a.el == EL0 && !a.read && a.write && !a.transactional && !a.nonfault &&
        !a.firstfault && !a.ls64 && !a.tagaccess && !a.a32lsmd
    | _, _ => false

private theorem checked_fields (a : AccessDescriptor) (h : checkedZero (some a) = true) :
    zeroFields a := by
  unfold checkedZero at h
  simp only at h
  split at h
  · rename_i hs hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    exact ⟨h.1, hs, hk, h.2⟩
  · cases h

private theorem checked_present {r : Option AccessDescriptor} (h : checkedZero r = true) :
    r.isSome := by
  cases r with
  | none => cases h
  | some => rfl

private theorem checked_run (m : SailM AccessDescriptor) (s : State)
    (h : checkedZero (runVal m s) = true) :
    let a := (runVal m s).get (checked_present h)
    (∃ t, m s = .ok a t) ∧ zeroFields a := by
  unfold runVal at *
  revert h
  cases m s with
  | ok a t => exact fun h => ⟨⟨t, rfl⟩, checked_fields a h⟩
  | error e t => intro h; cases h

-- Evaluate the Sail descriptor once for both the successful run and its scope fields.
private theorem checked : checkedZero (runVal (CreateAccDescDCZero false true) start) = true :=
  by decide +kernel

private def zeroAcc : AccessDescriptor :=
  (runVal (CreateAccDescDCZero false true) start).get (checked_present checked)

private theorem constructed : DcZeroDescS start.regs zeroAcc := by
  obtain ⟨t, run⟩ := (checked_run _ _ checked).1
  exact ⟨start, t, rfl, run⟩

private theorem fields : zeroFields zeroAcc := (checked_run _ _ checked).2

private theorem zeroAccess : accessOf zeroAcc true = ⟨false, false, true, true⟩ := by
  unfold accessOf
  rw [fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1]
  rfl

private theorem sameAccess : accessOf zeroAcc true = accessOf storeAcc true := by
  rw [zeroAccess]
  rfl

private theorem zeroScope : DcScope start 0#64 zeroAcc config where
  cfg := store_scope.cfg
  el0 := fields.1
  nonsecure := fields.2.1
  kind := ⟨fields.2.2.2.1, .inr (.inr ⟨fields.2.2.1, fields.2.2.2.2.1⟩)⟩
  plain := fields.2.2.2.2.2
  s1on := by rw [fields.2.2.1]; decide +kernel
  execEL0 := store_scope.execEL0
  aarch64 := store_scope.aarch64
  aa64el0 := store_scope.aa64el0
  noA32 := store_scope.noA32
  curSS := by rw [store_scope.curSS, store_scope.nonsecure, fields.2.1]
  noSPE := store_scope.noSPE
  debugQuiet := store_scope.debugQuiet
  descMem := by
    rw [sameAccess]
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
  refine ⟨start, config, zeroAcc, rfl, constructed, zeroScope, fields.2.2.1, zeroAccess, ?_, ?_⟩
  · rw [start_mem, sameAccess]
    apply of_target
    decide +kernel
  · rw [start_get]
    decide +kernel

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
