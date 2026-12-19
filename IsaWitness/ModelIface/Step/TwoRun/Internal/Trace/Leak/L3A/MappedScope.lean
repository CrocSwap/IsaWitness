/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Mem.Store

private def ns : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem of_ns {v : Option SecurityState} (h : ns v = true) :
    v = some .SS_NonSecure := by
  cases v with
  | none => cases h
  | some a => cases a <;> first | rfl | cases h

private theorem store_ns : storeAcc.ss = .SS_NonSecure :=
  Option.some.inj (of_ns (v := some storeAcc.ss) (by decide +kernel))

theorem store_scope : InScope start 0#64 storeAcc config where
  cfg := (Option.some_get _).symm
  el0 := by decide +kernel
  nonsecure := store_ns
  kind := .inl rfl
  plain := by decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by decide +kernel
  curSS := by rw [store_ns]; apply of_ns; decide +kernel
  noSPE := rfl
  debugQuiet := by
    have h : runVal (AArch64_GenerateDebugExceptions ()) start = some true ∨
        runVal (AArch64_GenerateDebugExceptions ()) start = some false := by decide +kernel
    refine ⟨?_, by decide +kernel⟩
    rcases h with h | h
    · exact ⟨true, h, .inr (by decide +kernel)⟩
    · exact ⟨false, h, .inl rfl⟩
  descMem := by
    intro a ha i hi
    rw [start_mem] at ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp walk_reads a ha) i (List.mem_range.mpr hi)
    rw [start_get]
    simpa [isMMIO, Bool.or_eq_true] using h

theorem memory : MemPremises start where
  lse2 := by decide +kernel
  noMTE2 := by decide +kernel
  noAlignCheck := by decide +kernel

theorem little : runVal (BigEndian storeAcc.acctype) start = some false := by decide +kernel

theorem store_ok {alt : Alt}
    (h : alt ∈ (translate config (memOf start) (accessOf storeAcc true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [start_mem] at h
  have ok := List.all_eq_true.mp walk_ok alt h
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
