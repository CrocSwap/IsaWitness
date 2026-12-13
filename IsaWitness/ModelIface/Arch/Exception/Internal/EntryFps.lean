/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryFps
import IsaWitness.ModelIface.Arch.Exception.Defs.EntryFps
public import IsaWitness.ModelIface.Arch.Exception.Internal.SveRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
import IsaWitness.ModelIface.Arch.Exception.Internal.Entry

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Register footprints for the segments of exception entry. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem sveFootprint_pairwise : sveFp.Pairwise (fun a b => overlap a b = false) := by decide
theorem sveFootprint_nodup : sveFp.Nodup := by decide
theorem postFootprint_pairwise : postFootprint.Pairwise (fun a b => overlap a b = false) := by
    decide
theorem postFootprint_nodup : postFootprint.Nodup := by decide

theorem entryFootprint_pairwise (el : BitVec 2) (h : el ≠ 0#2) :
    (entryFootprint el (sveFp ++ brbeFp ++ speSub)).Pairwise Disj := by
  unfold Disj
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem sveFootprint_subset (el : BitVec 2) (h : el ≠ 0#2) :
    sveFp ⊆ entryFootprint el (sveFp ++ brbeFp ++ speSub) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem postFootprint_subset (el : BitVec 2) (h : el ≠ 0#2) :
    postFootprint ⊆ entryFootprint el (sveFp ++ brbeFp ++ speSub) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem reportFootprint_pairwise (el : BitVec 2) (h : el ≠ 0#2) :
    (reportFootprint el).Pairwise (fun a b => overlap a b = false) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem reportFootprint_nodup (el : BitVec 2) (h : el ≠ 0#2) : (reportFootprint el).Nodup := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem reportFootprint_subset (el : BitVec 2) (h : el ≠ 0#2) :
    reportFootprint el ⊆ entryFootprint el (sveFp ++ brbeFp ++ speSub) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem saveFootprint_pairwise (el : BitVec 2) (h : el ≠ 0#2) :
    (saveFootprint el).Pairwise (fun a b => overlap a b = false) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem saveFootprint_nodup (el : BitVec 2) (h : el ≠ 0#2) : (saveFootprint el).Nodup := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

theorem saveFootprint_subset (el : BitVec 2) (h : el ≠ 0#2) :
    saveFootprint el ⊆ entryFootprint el (sveFp ++ brbeFp ++ speSub) := by
  rcases el_cases el h with rfl | rfl | rfl <;> decide

end IsaWitness.Std.Exception
