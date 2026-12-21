/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedCore
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedLoadScope.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem loadScope : InScope start 0#64 loadAcc config where
  cfg := store_scope.cfg
  el0 := store_scope.el0
  nonsecure := store_scope.nonsecure
  kind := .inl rfl
  plain := store_scope.plain
  s1on := store_scope.s1on
  execEL0 := store_scope.execEL0
  aarch64 := store_scope.aarch64
  aa64el0 := store_scope.aa64el0
  noA32 := store_scope.noA32
  curSS := store_scope.curSS
  noSPE := store_scope.noSPE
  debugQuiet := store_scope.debugQuiet
  descMem := by
    intro a ha
    rw [start_mem] at ha
    have same : (translate config (fun x => (lookup x).getD 0) (accessOf loadAcc true) 0#64).reads =
        (translate config (fun x => (lookup x).getD 0) (accessOf storeAcc true) 0#64).reads :=
      by decide +kernel
    rw [same, ← start_mem] at ha
    exact store_scope.descMem a ha

theorem load_leaf {alt : Alt}
    (ha : alt ∈ (translate config (memOf start) (accessOf loadAcc true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [start_mem] at ha
  have chk : (translate config (fun x => (lookup x).getD 0) (accessOf loadAcc true) 0#64).alts.all
      okAt = true := by decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
